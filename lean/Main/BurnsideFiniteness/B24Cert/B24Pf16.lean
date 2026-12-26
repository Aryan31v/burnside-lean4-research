import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf15

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p52317 : (c7042 a b) = (c7038 a b) := tc_col a b (p52316 a b) (p49783 a b) (p28134 a b)
theorem p52318 : (c7038 a b) = (c7042 a b) := tc_sym (p52317 a b)
theorem p52319 : (c7042 a b) = (c7038 a b) := tc_sym (p52318 a b)
theorem p52320 : (c3880 a b) = (c4901 a b) := tc_sym (p52315 a b)
theorem p52321 : (c3879 a b) = (c4902 a b) := tc_col a b (p52320 a b) (p12824 a b) (p16769 a b)
theorem p52322 : (c4902 a b) = (c3879 a b) := tc_sym (p52321 a b)
theorem p52323 : (c3880 a b) = (c4901 a b) := tc_sym (p52315 a b)
theorem p52324 : (c4909 a b) = (c4083 a b) := tc_col a b (p52323 a b) (p16889 a b) (p48633 a b)
theorem p52325 : (c4083 a b) = (c4909 a b) := tc_sym (p52324 a b)
theorem p52326 : (c4909 a b) = (c4083 a b) := tc_sym (p52325 a b)
theorem p52327 : (c3880 a b) = (c4901 a b) := tc_sym (p52315 a b)
theorem p52328 : (c3880 a b) * TCGen.eval a b TCGen.B = (c4123 a b) := tc_cong a b (p52327 a b) (p44721 a b) rfl
theorem p52329 : (c4123 a b) * TCGen.eval a b TCGen.b = (c3880 a b) := tc_inv a b (p52328 a b)
theorem p52330 : (c7038 a b) = (c7042 a b) := tc_sym (p52319 a b)
theorem p52331 : (c7038 a b) * TCGen.eval a b TCGen.A = (c3882 a b) := tc_cong a b (p52330 a b) (p49784 a b) rfl
theorem p52332 : (c3882 a b) * TCGen.eval a b TCGen.a = (c7038 a b) := tc_inv a b (p52331 a b)
theorem p52333 : (c7038 a b) = (c7042 a b) := tc_sym (p52319 a b)
theorem p52334 : (c7038 a b) * TCGen.eval a b TCGen.B = (c7043 a b) := tc_cong a b (p52333 a b) (p28148 a b) rfl
theorem p52335 : (c7043 a b) * TCGen.eval a b TCGen.b = (c7038 a b) := tc_inv a b (p52334 a b)
theorem p52336 : (c3879 a b) = (c4902 a b) := tc_sym (p52322 a b)
theorem p52337 : (c7844 a b) = (c4084 a b) := tc_col a b (p52336 a b) (p47585 a b) (p47588 a b)
theorem p52338 : (c4084 a b) = (c7844 a b) := tc_sym (p52337 a b)
theorem p52339 : (c7844 a b) = (c4084 a b) := tc_sym (p52338 a b)
theorem p52340 : (c3879 a b) = (c4902 a b) := tc_sym (p52322 a b)
theorem p52341 : (c3879 a b) * TCGen.eval a b TCGen.b = (c4903 a b) := tc_cong a b (p52340 a b) (p16771 a b) rfl
theorem p52342 : (c4903 a b) * TCGen.eval a b TCGen.B = (c3879 a b) := tc_inv a b (p52341 a b)
theorem p52343 : (c4083 a b) = (c4909 a b) := tc_sym (p52326 a b)
theorem p52344 : (c4083 a b) * TCGen.eval a b TCGen.a = (c3880 a b) := tc_cong a b (p52343 a b) (p16890 a b) rfl
theorem p52345 : (c3880 a b) * TCGen.eval a b TCGen.A = (c4083 a b) := tc_inv a b (p52344 a b)
theorem p52346 : (c4083 a b) = (c4909 a b) := tc_sym (p52326 a b)
theorem p52347 : (c4083 a b) * TCGen.eval a b TCGen.b = (c4908 a b) := tc_cong a b (p52346 a b) (p16788 a b) rfl
theorem p52348 : (c4908 a b) * TCGen.eval a b TCGen.B = (c4083 a b) := tc_inv a b (p52347 a b)
theorem p52349 : (c4084 a b) = (c7844 a b) := tc_sym (p52339 a b)
theorem p52350 : (c4084 a b) * TCGen.eval a b TCGen.A = (c3879 a b) := tc_cong a b (p52349 a b) (p47586 a b) rfl
theorem p52351 : (c3879 a b) * TCGen.eval a b TCGen.a = (c4084 a b) := tc_inv a b (p52350 a b)
theorem p52352 : (c4084 a b) = (c7844 a b) := tc_sym (p52339 a b)
theorem p52353 : (c8292 a b) = (c3687 a b) := tc_col a b (p52352 a b) (p47388 a b) (p49798 a b)
theorem p52354 : (c3687 a b) = (c8292 a b) := tc_sym (p52353 a b)
theorem p52355 : (c8292 a b) = (c3687 a b) := tc_sym (p52354 a b)
theorem p52356 : (c3687 a b) = (c8292 a b) := tc_sym (p52355 a b)
theorem p52357 : (c7159 a b) = (c3032 a b) := tc_col a b (p52356 a b) (p30415 a b) (p42444 a b)
theorem p52358 : (c3032 a b) = (c7159 a b) := tc_sym (p52357 a b)
theorem p52359 : (c7159 a b) = (c3032 a b) := tc_sym (p52358 a b)
theorem p52360 : (c3687 a b) = (c8292 a b) := tc_sym (p52355 a b)
theorem p52361 : (c3687 a b) * TCGen.eval a b TCGen.b = (c4084 a b) := tc_cong a b (p52360 a b) (p47389 a b) rfl
theorem p52362 : (c4084 a b) * TCGen.eval a b TCGen.B = (c3687 a b) := tc_inv a b (p52361 a b)
theorem p52363 : (c3687 a b) = (c8292 a b) := tc_sym (p52355 a b)
theorem p52364 : (c3686 a b) = (c8297 a b) := tc_col a b (p52363 a b) (p12233 a b) (p42455 a b)
theorem p52365 : (c8297 a b) = (c3686 a b) := tc_sym (p52364 a b)
theorem p52366 : (c3032 a b) = (c7159 a b) := tc_sym (p52359 a b)
theorem p52367 : (c3032 a b) * TCGen.eval a b TCGen.a = (c3687 a b) := tc_cong a b (p52366 a b) (p30414 a b) rfl
theorem p52368 : (c3687 a b) * TCGen.eval a b TCGen.A = (c3032 a b) := tc_inv a b (p52367 a b)
theorem p52369 : (c3032 a b) = (c7159 a b) := tc_sym (p52359 a b)
theorem p52370 : (c7144 a b) = (c7158 a b) := tc_col a b (p52369 a b) (p38942 a b) (p30413 a b)
theorem p52371 : (c7158 a b) = (c7144 a b) := tc_sym (p52370 a b)
theorem p52372 : (c3686 a b) = (c8297 a b) := tc_sym (p52365 a b)
theorem p52373 : (c4085 a b) = (c8298 a b) := tc_col a b (p52372 a b) (p47769 a b) (p42457 a b)
theorem p52374 : (c8298 a b) = (c4085 a b) := tc_sym (p52373 a b)
theorem p52375 : (c7144 a b) = (c7158 a b) := tc_sym (p52371 a b)
theorem p52376 : (c7144 a b) * TCGen.eval a b TCGen.A = (c7114 a b) := tc_cong a b (p52375 a b) (p30411 a b) rfl
theorem p52377 : (c7114 a b) * TCGen.eval a b TCGen.a = (c7144 a b) := tc_inv a b (p52376 a b)
theorem p52378 : (c4085 a b) = (c8298 a b) := tc_sym (p52374 a b)
theorem p52379 : (c4086 a b) = (c8299 a b) := tc_col a b (p52378 a b) (p13911 a b) (p42459 a b)
theorem p52380 : (c8299 a b) = (c4086 a b) := tc_sym (p52379 a b)
theorem p52381 : (c4086 a b) = (c8299 a b) := tc_sym (p52380 a b)
theorem p52382 : (c8296 a b) = (c8300 a b) := tc_col a b (p52381 a b) (p47379 a b) (p42461 a b)
theorem p52383 : (c8300 a b) = (c8296 a b) := tc_sym (p52382 a b)
theorem p52384 : (c8296 a b) = (c8300 a b) := tc_sym (p52383 a b)
theorem p52385 : (c9185 a b) = (c8301 a b) := tc_col a b (p52384 a b) (p49667 a b) (p42463 a b)
theorem p52386 : (c8301 a b) = (c9185 a b) := tc_sym (p52385 a b)
theorem p52387 : (c9185 a b) = (c8301 a b) := tc_sym (p52386 a b)
theorem p52388 : (c8301 a b) = (c9185 a b) := tc_sym (p52387 a b)
theorem p52389 : (c8301 a b) * TCGen.eval a b TCGen.A = (c8756 a b) := tc_cong a b (p52388 a b) (p49665 a b) rfl
theorem p52390 : (c8756 a b) * TCGen.eval a b TCGen.a = (c8301 a b) := tc_inv a b (p52389 a b)
theorem p52391 : (c8301 a b) = (c9185 a b) := tc_sym (p52387 a b)
theorem p52392 : (c8301 a b) * TCGen.eval a b TCGen.b = (c8296 a b) := tc_cong a b (p52391 a b) (p49666 a b) rfl
theorem p52393 : (c8296 a b) * TCGen.eval a b TCGen.B = (c8301 a b) := tc_inv a b (p52392 a b)
theorem p52394 : (c8301 a b) = (c9185 a b) := tc_sym (p52387 a b)
theorem p52395 : (c1497 a b) = (c9192 a b) := tc_col a b (p52394 a b) (p42465 a b) (p49721 a b)
theorem p52396 : (c9192 a b) = (c1497 a b) := tc_sym (p52395 a b)
theorem p52397 : (c1497 a b) = (c9192 a b) := tc_sym (p52396 a b)
theorem p52398 : (c2335 a b) = (c9193 a b) := tc_col a b (p52397 a b) (p7516 a b) (p49723 a b)
theorem p52399 : (c9193 a b) = (c2335 a b) := tc_sym (p52398 a b)
theorem p52400 : (c2335 a b) = (c9193 a b) := tc_sym (p52399 a b)
theorem p52401 : (c6921 a b) = (c845 a b) := tc_col a b (p52400 a b) (p48745 a b) (p49725 a b)
theorem p52402 : (c845 a b) = (c6921 a b) := tc_sym (p52401 a b)
theorem p52403 : (c6921 a b) = (c845 a b) := tc_sym (p52402 a b)
theorem p52404 : (c845 a b) = (c6921 a b) := tc_sym (p52403 a b)
theorem p52405 : (c846 a b) = (c6922 a b) := tc_col a b (p52404 a b) (p2482 a b) (p27760 a b)
theorem p52406 : (c6922 a b) = (c846 a b) := tc_sym (p52405 a b)
theorem p52407 : (c845 a b) = (c6921 a b) := tc_sym (p52403 a b)
theorem p52408 : (c8278 a b) = (c6924 a b) := tc_col a b (p52407 a b) (p42370 a b) (p48741 a b)
theorem p52409 : (c6924 a b) = (c8278 a b) := tc_sym (p52408 a b)
theorem p52410 : (c8278 a b) = (c6924 a b) := tc_sym (p52409 a b)
theorem p52411 : (c845 a b) = (c6921 a b) := tc_sym (p52403 a b)
theorem p52412 : (c845 a b) * TCGen.eval a b TCGen.b = (c2335 a b) := tc_cong a b (p52411 a b) (p48744 a b) rfl
theorem p52413 : (c2335 a b) * TCGen.eval a b TCGen.B = (c845 a b) := tc_inv a b (p52412 a b)
theorem p52414 : (c845 a b) = (c6921 a b) := tc_sym (p52403 a b)
theorem p52415 : (c844 a b) = (c8280 a b) := tc_col a b (p52414 a b) (p2481 a b) (p48747 a b)
theorem p52416 : (c8280 a b) = (c844 a b) := tc_sym (p52415 a b)
theorem p52417 : (c846 a b) = (c6922 a b) := tc_sym (p52406 a b)
theorem p52418 : (c846 a b) * TCGen.eval a b TCGen.a = (c6923 a b) := tc_cong a b (p52417 a b) (p27762 a b) rfl
theorem p52419 : (c6923 a b) * TCGen.eval a b TCGen.A = (c846 a b) := tc_inv a b (p52418 a b)
theorem p52420 : (c6924 a b) = (c8278 a b) := tc_sym (p52410 a b)
theorem p52421 : (c6924 a b) * TCGen.eval a b TCGen.a = (c845 a b) := tc_cong a b (p52420 a b) (p42369 a b) rfl
theorem p52423 : (c6924 a b) = (c8278 a b) := tc_sym (p52410 a b)
theorem p52424 : (c8281 a b) = (c8277 a b) := tc_col a b (p52423 a b) (p42377 a b) (p42368 a b)
theorem p52425 : (c8277 a b) = (c8281 a b) := tc_sym (p52424 a b)
theorem p52426 : (c8281 a b) = (c8277 a b) := tc_sym (p52425 a b)
theorem p52427 : (c844 a b) = (c8280 a b) := tc_sym (p52416 a b)
theorem p52428 : (c8288 a b) = (c8286 a b) := tc_col a b (p52427 a b) (p42432 a b) (p42426 a b)
theorem p52429 : (c8286 a b) = (c8288 a b) := tc_sym (p52428 a b)
theorem p52430 : (c8288 a b) = (c8286 a b) := tc_sym (p52429 a b)
theorem p52431 : (c8277 a b) = (c8281 a b) := tc_sym (p52426 a b)
theorem p52432 : (c8277 a b) * TCGen.eval a b TCGen.B = (c6924 a b) := tc_cong a b (p52431 a b) (p42378 a b) rfl
theorem p52434 : (c8286 a b) = (c8288 a b) := tc_sym (p52430 a b)
theorem p52435 : (c8286 a b) * TCGen.eval a b TCGen.a = (c844 a b) := tc_cong a b (p52434 a b) (p42431 a b) rfl
theorem p52436 : (c844 a b) * TCGen.eval a b TCGen.A = (c8286 a b) := tc_inv a b (p52435 a b)
theorem p52437 : (c8286 a b) = (c8288 a b) := tc_sym (p52430 a b)
theorem p52438 : (c8286 a b) * TCGen.eval a b TCGen.A = (c8445 a b) := tc_cong a b (p52437 a b) (p43559 a b) rfl
theorem p52439 : (c8445 a b) * TCGen.eval a b TCGen.a = (c8286 a b) := tc_inv a b (p52438 a b)
theorem p52440 : (c8286 a b) = (c8288 a b) := tc_sym (p52430 a b)
theorem p52441 : (c8286 a b) * TCGen.eval a b TCGen.b = (c5291 a b) := tc_cong a b (p52440 a b) (p42539 a b) rfl
theorem p52442 : (c5291 a b) * TCGen.eval a b TCGen.B = (c8286 a b) := tc_inv a b (p52441 a b)
theorem p52443 : (c8530 a b) * TCGen.eval a b TCGen.b = (c4600 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c560 a b)) (p1667 a b)) (p1669 a b)) (p52302 a b)) (p52294 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c560 a b)) (p1637 a b)) (p1681 a b)) (p30748 a b)) (p30756 a b)) (p15733 a b)) (p15731 a b)) (p15729 a b)) rfl
theorem p52444 : (c8530 a b) = (c9034 a b) := tc_col_i a b (p52443 a b) (p48154 a b) rfl
theorem p52445 : (c9034 a b) = (c8530 a b) := tc_sym (p52444 a b)
theorem p52446 : (c8530 a b) = (c9034 a b) := tc_sym (p52445 a b)
theorem p52447 : (c8531 a b) = (c9035 a b) := tc_col a b (p52446 a b) (p44269 a b) (p48156 a b)
theorem p52448 : (c9035 a b) = (c8531 a b) := tc_sym (p52447 a b)
theorem p52449 : (c8530 a b) = (c9034 a b) := tc_sym (p52445 a b)
theorem p52450 : (c8530 a b) * TCGen.eval a b TCGen.b = (c4600 a b) := tc_cong a b (p52449 a b) (p48155 a b) rfl
theorem p52451 : (c4600 a b) * TCGen.eval a b TCGen.B = (c8530 a b) := tc_inv a b (p52450 a b)
theorem p52452 : (c8531 a b) = (c9035 a b) := tc_sym (p52448 a b)
theorem p52453 : (c8531 a b) * TCGen.eval a b TCGen.a = (c8548 a b) := tc_cong a b (p52452 a b) (p52297 a b) rfl
theorem p52454 : (c8548 a b) * TCGen.eval a b TCGen.A = (c8531 a b) := tc_inv a b (p52453 a b)
theorem p52455 : (c6847 a b) * TCGen.eval a b TCGen.a = (c1935 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c560 a b)) (p1667 a b)) (p7428 a b)) (p4118 a b)) (p31593 a b)) (p27508 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c560 a b)) (p1637 a b)) (p1681 a b)) (p30748 a b)) (p30750 a b)) (p18079 a b)) (p18047 a b)) (p5138 a b)) (p20431 a b)) (p5743 a b)) (p15585 a b)) rfl
theorem p52456 : (c6847 a b) = (c8722 a b) := tc_col_i a b (p52455 a b) (p45901 a b) rfl
theorem p52457 : (c8722 a b) = (c6847 a b) := tc_sym (p52456 a b)
theorem p52458 : (c6847 a b) = (c8722 a b) := tc_sym (p52457 a b)
theorem p52459 : (c6847 a b) * TCGen.eval a b TCGen.a = (c1935 a b) := tc_cong a b (p52458 a b) (p45900 a b) rfl
theorem p52460 : (c1935 a b) * TCGen.eval a b TCGen.A = (c6847 a b) := tc_inv a b (p52459 a b)
theorem p52461 : (c6847 a b) = (c8722 a b) := tc_sym (p52457 a b)
theorem p52462 : (c6848 a b) = (c8721 a b) := tc_col a b (p52461 a b) (p27510 a b) (p45899 a b)
theorem p52463 : (c8721 a b) = (c6848 a b) := tc_sym (p52462 a b)
theorem p52464 : (c6848 a b) = (c8721 a b) := tc_sym (p52463 a b)
theorem p52465 : (c9398 a b) = (c8720 a b) := tc_col a b (p52464 a b) (p51713 a b) (p45897 a b)
theorem p52466 : (c8720 a b) = (c9398 a b) := tc_sym (p52465 a b)
theorem p52467 : (c9398 a b) = (c8720 a b) := tc_sym (p52466 a b)
theorem p52468 : (c8720 a b) = (c9398 a b) := tc_sym (p52467 a b)
theorem p52469 : (c8720 a b) * TCGen.eval a b TCGen.a = (c6848 a b) := tc_cong a b (p52468 a b) (p51714 a b) rfl
theorem p52470 : (c6848 a b) * TCGen.eval a b TCGen.A = (c8720 a b) := tc_inv a b (p52469 a b)
theorem p52471 : (c8720 a b) = (c9398 a b) := tc_sym (p52467 a b)
theorem p52472 : (c8720 a b) * TCGen.eval a b TCGen.A = (c9130 a b) := tc_cong a b (p52471 a b) (p51602 a b) rfl
theorem p52473 : (c9130 a b) * TCGen.eval a b TCGen.a = (c8720 a b) := tc_inv a b (p52472 a b)
theorem p52474 : (c8720 a b) = (c9398 a b) := tc_sym (p52467 a b)
theorem p52475 : (c8720 a b) * TCGen.eval a b TCGen.b = (c9115 a b) := tc_cong a b (p52474 a b) (p51616 a b) rfl
theorem p52476 : (c9115 a b) * TCGen.eval a b TCGen.B = (c8720 a b) := tc_inv a b (p52475 a b)
theorem p52477 : (c3034 a b) * TCGen.eval a b TCGen.a = (c9469 a b) := rfl
theorem p52478 : (c9469 a b) * TCGen.eval a b TCGen.A = (c3034 a b) := tc_inv a b (p52477 a b)
theorem p52479 : (c9469 a b) * TCGen.eval a b TCGen.a = (c9470 a b) := rfl
theorem p52481 : (c9470 a b) * TCGen.eval a b TCGen.b = (c3667 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c566 a b)) (p1653 a b)) (p47489 a b)) (p9960 a b)) (p52477 a b)) (p52479 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c566 a b)) (p6330 a b)) (p1239 a b)) (p7114 a b)) (p47736 a b)) (p12189 a b)) (p12186 a b)) rfl
theorem p52483 : (c9469 a b) * TCGen.eval a b TCGen.b = (c4719 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c566 a b)) (p1653 a b)) (p47489 a b)) (p9960 a b)) (p9958 a b)) (p9957 a b)) (p52477 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c566 a b)) (p1653 a b)) (p42672 a b)) (p47500 a b)) (p17016 a b)) (p17017 a b)) (p17015 a b)) (p16241 a b)) (p52149 a b)) (p52148 a b)) rfl
theorem p52484 : (c9469 a b) = (c9135 a b) := tc_col_i a b (p52483 a b) (p49358 a b) rfl
theorem p52485 : (c9135 a b) = (c9469 a b) := tc_sym (p52484 a b)
theorem p52486 : (c9469 a b) = (c9135 a b) := tc_sym (p52485 a b)
theorem p52487 : (c9135 a b) = (c9469 a b) := tc_sym (p52486 a b)
theorem p52488 : (c9135 a b) * TCGen.eval a b TCGen.a = (c9470 a b) := tc_cong a b (p52487 a b) (p52479 a b) rfl
theorem p52489 : (c9470 a b) * TCGen.eval a b TCGen.A = (c9135 a b) := tc_inv a b (p52488 a b)
theorem p52490 : (c9135 a b) = (c9469 a b) := tc_sym (p52486 a b)
theorem p52491 : (c9135 a b) * TCGen.eval a b TCGen.A = (c3034 a b) := tc_cong a b (p52490 a b) (p52478 a b) rfl
theorem p52492 : (c3034 a b) * TCGen.eval a b TCGen.a = (c9135 a b) := tc_inv a b (p52491 a b)
theorem p52493 : (c1372 a b) * TCGen.eval a b TCGen.a = (c1238 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c566 a b)) (p1653 a b)) (p47489 a b)) (p48565 a b)) (p39587 a b)) (p39586 a b)) (p49969 a b)) (p4114 a b)) (p4112 a b)) (p4111 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c566 a b)) (p1653 a b)) (p1655 a b)) (p46809 a b)) (p5005 a b)) (p5004 a b)) (p31000 a b)) rfl
theorem p52494 : (c1238 a b) * TCGen.eval a b TCGen.A = (c1372 a b) := tc_inv a b (p52493 a b)
theorem p52495 : (c706 a b) * TCGen.eval a b TCGen.a = (c1982 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p47489 a b)) (p22405 a b)) (p8047 a b)) (p42789 a b)) (p49953 a b)) (p2106 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p1655 a b)) (p46809 a b)) (p5005 a b)) (p30403 a b)) (p6155 a b)) rfl
theorem p52496 : (c1982 a b) * TCGen.eval a b TCGen.A = (c706 a b) := tc_inv a b (p52495 a b)
theorem p52497 : (c7316 a b) * TCGen.eval a b TCGen.b = (c7298 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p47489 a b)) (p9960 a b)) (p48562 a b)) (p39590 a b)) (p5793 a b)) (p32113 a b)) (p31859 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p42672 a b)) (p9283 a b)) (p9281 a b)) (p32570 a b)) rfl
theorem p52498 : (c7316 a b) = (c7299 a b) := tc_col_i a b (p52497 a b) (p31779 a b) rfl
theorem p52499 : (c7299 a b) = (c7316 a b) := tc_sym (p52498 a b)
theorem p52500 : (c7316 a b) = (c7299 a b) := tc_sym (p52499 a b)
theorem p52501 : (c7299 a b) = (c7316 a b) := tc_sym (p52500 a b)
theorem p52502 : (c7342 a b) = (c7315 a b) := tc_col a b (p52501 a b) (p32175 a b) (p31860 a b)
theorem p52503 : (c7315 a b) = (c7342 a b) := tc_sym (p52502 a b)
theorem p52504 : (c7342 a b) = (c7315 a b) := tc_sym (p52503 a b)
theorem p52505 : (c7299 a b) = (c7316 a b) := tc_sym (p52500 a b)
theorem p52506 : (c2814 a b) = (c7317 a b) := tc_col a b (p52505 a b) (p32229 a b) (p31861 a b)
theorem p52507 : (c7317 a b) = (c2814 a b) := tc_sym (p52506 a b)
theorem p52508 : (c7315 a b) = (c7342 a b) := tc_sym (p52504 a b)
theorem p52509 : (c7315 a b) * TCGen.eval a b TCGen.a = (c7299 a b) := tc_cong a b (p52508 a b) (p32174 a b) rfl
theorem p52510 : (c7299 a b) * TCGen.eval a b TCGen.A = (c7315 a b) := tc_inv a b (p52509 a b)
theorem p52511 : (c7315 a b) = (c7342 a b) := tc_sym (p52504 a b)
theorem p52512 : (c1869 a b) = (c7341 a b) := tc_col a b (p52511 a b) (p32112 a b) (p32173 a b)
theorem p52513 : (c7341 a b) = (c1869 a b) := tc_sym (p52512 a b)
theorem p52514 : (c2814 a b) = (c7317 a b) := tc_sym (p52507 a b)
theorem p52515 : (c7374 a b) = (c5013 a b) := tc_col a b (p52514 a b) (p32572 a b) (p38383 a b)
theorem p52516 : (c5013 a b) = (c7374 a b) := tc_sym (p52515 a b)
theorem p52517 : (c7374 a b) = (c5013 a b) := tc_sym (p52516 a b)
theorem p52518 : (c1869 a b) = (c7341 a b) := tc_sym (p52513 a b)
theorem p52519 : (c8258 a b) = (c6963 a b) := tc_col a b (p52518 a b) (p42316 a b) (p38845 a b)
theorem p52520 : (c6963 a b) = (c8258 a b) := tc_sym (p52519 a b)
theorem p52521 : (c8258 a b) = (c6963 a b) := tc_sym (p52520 a b)
theorem p52522 : (c5013 a b) = (c7374 a b) := tc_sym (p52517 a b)
theorem p52523 : (c5013 a b) * TCGen.eval a b TCGen.A = (c2814 a b) := tc_cong a b (p52522 a b) (p32573 a b) rfl
theorem p52524 : (c2814 a b) * TCGen.eval a b TCGen.a = (c5013 a b) := tc_inv a b (p52523 a b)
theorem p52525 : (c6963 a b) = (c8258 a b) := tc_sym (p52521 a b)
theorem p52526 : (c6963 a b) * TCGen.eval a b TCGen.a = (c1869 a b) := tc_cong a b (p52525 a b) (p42315 a b) rfl
theorem p52527 : (c1869 a b) * TCGen.eval a b TCGen.A = (c6963 a b) := tc_inv a b (p52526 a b)
theorem p52528 : (c6963 a b) = (c8258 a b) := tc_sym (p52521 a b)
theorem p52529 : (c6930 a b) = (c6959 a b) := tc_col a b (p52528 a b) (p27870 a b) (p42314 a b)
theorem p52530 : (c6959 a b) = (c6930 a b) := tc_sym (p52529 a b)
theorem p52531 : (c6930 a b) = (c6959 a b) := tc_sym (p52530 a b)
theorem p52532 : (c5666 a b) = (c8246 a b) := tc_col a b (p52531 a b) (p38814 a b) (p42278 a b)
theorem p52533 : (c8246 a b) = (c5666 a b) := tc_sym (p52532 a b)
theorem p52534 : (c6930 a b) = (c6959 a b) := tc_sym (p52530 a b)
theorem p52535 : (c6978 a b) = (c6912 a b) := tc_col a b (p52534 a b) (p27909 a b) (p27859 a b)
theorem p52536 : (c6912 a b) = (c6978 a b) := tc_sym (p52535 a b)
theorem p52537 : (c6978 a b) = (c6912 a b) := tc_sym (p52536 a b)
theorem p52538 : (c5666 a b) = (c8246 a b) := tc_sym (p52533 a b)
theorem p52539 : (c6928 a b) = (c8247 a b) := tc_col a b (p52538 a b) (p38790 a b) (p42280 a b)
theorem p52540 : (c8247 a b) = (c6928 a b) := tc_sym (p52539 a b)
theorem p52541 : (c6912 a b) = (c6978 a b) := tc_sym (p52537 a b)
theorem p52542 : (c6912 a b) * TCGen.eval a b TCGen.a = (c6930 a b) := tc_cong a b (p52541 a b) (p27908 a b) rfl
theorem p52543 : (c6930 a b) * TCGen.eval a b TCGen.A = (c6912 a b) := tc_inv a b (p52542 a b)
theorem p52544 : (c6912 a b) = (c6978 a b) := tc_sym (p52537 a b)
theorem p52545 : (c6955 a b) = (c1848 a b) := tc_col a b (p52544 a b) (p27846 a b) (p38841 a b)
theorem p52546 : (c1848 a b) = (c6955 a b) := tc_sym (p52545 a b)
theorem p52547 : (c6955 a b) = (c1848 a b) := tc_sym (p52546 a b)
theorem p52548 : (c6912 a b) = (c6978 a b) := tc_sym (p52537 a b)
theorem p52549 : (c3959 a b) = (c6977 a b) := tc_col a b (p52548 a b) (p27700 a b) (p27907 a b)
theorem p52550 : (c6977 a b) = (c3959 a b) := tc_sym (p52549 a b)
theorem p52551 : (c6928 a b) = (c8247 a b) := tc_sym (p52540 a b)
theorem p52552 : (c7018 a b) = (c8248 a b) := tc_col a b (p52551 a b) (p28003 a b) (p42282 a b)
theorem p52553 : (c8248 a b) = (c7018 a b) := tc_sym (p52552 a b)
theorem p52554 : (c1848 a b) = (c6955 a b) := tc_sym (p52547 a b)
theorem p52555 : (c8578 a b) = (c3958 a b) := tc_col a b (p52554 a b) (p44938 a b) (p27848 a b)
theorem p52556 : (c3958 a b) = (c8578 a b) := tc_sym (p52555 a b)
theorem p52557 : (c8578 a b) = (c3958 a b) := tc_sym (p52556 a b)
theorem p52558 : (c1848 a b) = (c6955 a b) := tc_sym (p52547 a b)
theorem p52559 : (c1848 a b) * TCGen.eval a b TCGen.B = (c6912 a b) := tc_cong a b (p52558 a b) (p27847 a b) rfl
theorem p52560 : (c6912 a b) * TCGen.eval a b TCGen.b = (c1848 a b) := tc_inv a b (p52559 a b)
theorem p52561 : (c3959 a b) = (c6977 a b) := tc_sym (p52550 a b)
theorem p52562 : (c7009 a b) = (c6976 a b) := tc_col a b (p52561 a b) (p27982 a b) (p27905 a b)
theorem p52563 : (c6976 a b) = (c7009 a b) := tc_sym (p52562 a b)
theorem p52564 : (c7009 a b) = (c6976 a b) := tc_sym (p52563 a b)
theorem p52565 : (c7018 a b) = (c8248 a b) := tc_sym (p52553 a b)
theorem p52566 : (c7018 a b) * TCGen.eval a b TCGen.a = (c6927 a b) := tc_cong a b (p52565 a b) (p42284 a b) rfl
theorem p52567 : (c6927 a b) * TCGen.eval a b TCGen.A = (c7018 a b) := tc_inv a b (p52566 a b)
theorem p52568 : (c3958 a b) = (c8578 a b) := tc_sym (p52557 a b)
theorem p52569 : (c3957 a b) = (c8579 a b) := tc_col a b (p52568 a b) (p13065 a b) (p44940 a b)
theorem p52570 : (c8579 a b) = (c3957 a b) := tc_sym (p52569 a b)
theorem p52571 : (c3958 a b) = (c8578 a b) := tc_sym (p52557 a b)
theorem p52572 : (c3958 a b) * TCGen.eval a b TCGen.A = (c9453 a b) := tc_cong a b (p52571 a b) (p52213 a b) rfl
theorem p52573 : (c9453 a b) * TCGen.eval a b TCGen.a = (c3958 a b) := tc_inv a b (p52572 a b)
theorem p52574 : (c3958 a b) = (c8578 a b) := tc_sym (p52557 a b)
theorem p52575 : (c3958 a b) * TCGen.eval a b TCGen.B = (c1848 a b) := tc_cong a b (p52574 a b) (p44939 a b) rfl
theorem p52576 : (c1848 a b) * TCGen.eval a b TCGen.b = (c3958 a b) := tc_inv a b (p52575 a b)
theorem p52577 : (c6976 a b) = (c7009 a b) := tc_sym (p52564 a b)
theorem p52578 : (c6976 a b) * TCGen.eval a b TCGen.a = (c3959 a b) := tc_cong a b (p52577 a b) (p27981 a b) rfl
theorem p52579 : (c3959 a b) * TCGen.eval a b TCGen.A = (c6976 a b) := tc_inv a b (p52578 a b)
theorem p52580 : (c6976 a b) = (c7009 a b) := tc_sym (p52564 a b)
theorem p52581 : (c6976 a b) * TCGen.eval a b TCGen.B = (c7008 a b) := tc_cong a b (p52580 a b) (p27980 a b) rfl
theorem p52583 : (c3957 a b) = (c8579 a b) := tc_sym (p52570 a b)
theorem p52584 : (c3957 a b) * TCGen.eval a b TCGen.a = (c8580 a b) := tc_cong a b (p52583 a b) (p44942 a b) rfl
theorem p52585 : (c8580 a b) * TCGen.eval a b TCGen.A = (c3957 a b) := tc_inv a b (p52584 a b)
theorem p52586 : (c1868 a b) * TCGen.eval a b TCGen.B = (c9471 a b) := rfl
theorem p52587 : (c9471 a b) * TCGen.eval a b TCGen.b = (c1868 a b) := tc_inv a b (p52586 a b)
theorem p52588 : (c9471 a b) * TCGen.eval a b TCGen.B = (c7315 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p47489 a b)) (p48565 a b)) (p39588 a b)) (p39590 a b)) (p52586 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p1655 a b)) (p42749 a b)) (p9281 a b)) (p9279 a b)) (p32228 a b)) (p52510 a b)) rfl
theorem p52589 : (c7315 a b) * TCGen.eval a b TCGen.b = (c9471 a b) := tc_inv a b (p52588 a b)
theorem p52590 : (c5414 a b) * TCGen.eval a b TCGen.a = (c9472 a b) := rfl
theorem p52591 : (c9472 a b) * TCGen.eval a b TCGen.A = (c5414 a b) := tc_inv a b (p52590 a b)
theorem p52592 : (c9472 a b) * TCGen.eval a b TCGen.b = (c9473 a b) := rfl
theorem p52594 : (c9473 a b) * TCGen.eval a b TCGen.b = (c9474 a b) := rfl
theorem p52595 : (c9474 a b) * TCGen.eval a b TCGen.B = (c9473 a b) := tc_inv a b (p52594 a b)
theorem p52596 : (c9474 a b) * TCGen.eval a b TCGen.a = (c2815 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p47489 a b)) (p22405 a b)) (p8053 a b)) (p8051 a b)) (p45709 a b)) (p41472 a b)) (p50930 a b)) (p21002 a b)) (p21004 a b)) (p52590 a b)) (p52592 a b)) (p52594 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p42672 a b)) (p9283 a b)) (p9281 a b)) rfl
theorem p52597 : (c2815 a b) * TCGen.eval a b TCGen.A = (c9474 a b) := tc_inv a b (p52596 a b)
theorem p52598 : (c8346 a b) * TCGen.eval a b TCGen.a = (c9475 a b) := rfl
theorem p52599 : (c9475 a b) * TCGen.eval a b TCGen.A = (c8346 a b) := tc_inv a b (p52598 a b)
theorem p52600 : (c9475 a b) * TCGen.eval a b TCGen.B = (c3033 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p47489 a b)) (p22405 a b)) (p8047 a b)) (p42683 a b)) (p42682 a b)) (p42789 a b)) (p42787 a b)) (p42785 a b)) (p42784 a b)) (p52598 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p47489 a b)) (p9960 a b)) (p9958 a b)) (p47711 a b)) (p47710 a b)) rfl
theorem p52601 : (c3033 a b) * TCGen.eval a b TCGen.b = (c9475 a b) := tc_inv a b (p52600 a b)
theorem p52602 : (c9472 a b) * TCGen.eval a b TCGen.B = (c9476 a b) := rfl
theorem p52603 : (c9476 a b) * TCGen.eval a b TCGen.b = (c9472 a b) := tc_inv a b (p52602 a b)
theorem p52604 : (c9476 a b) * TCGen.eval a b TCGen.B = (c9474 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p47489 a b)) (p22405 a b)) (p8047 a b)) (p8045 a b)) (p45709 a b)) (p41472 a b)) (p12660 a b)) (p50848 a b)) (p21004 a b)) (p52590 a b)) (p52602 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p1655 a b)) (p42749 a b)) (p9281 a b)) (p52597 a b)) rfl
theorem p52605 : (c9474 a b) * TCGen.eval a b TCGen.b = (c9476 a b) := tc_inv a b (p52604 a b)
theorem p52606 : (c6215 a b) * TCGen.eval a b TCGen.a = (c9477 a b) := rfl
theorem p52607 : (c9477 a b) * TCGen.eval a b TCGen.A = (c6215 a b) := tc_inv a b (p52606 a b)
theorem p52608 : (c9477 a b) * TCGen.eval a b TCGen.b = (c9478 a b) := rfl
theorem p52610 : (c9478 a b) * TCGen.eval a b TCGen.a = (c9479 a b) := rfl
theorem p52611 : (c9479 a b) * TCGen.eval a b TCGen.A = (c9478 a b) := tc_inv a b (p52610 a b)
theorem p52612 : (c9479 a b) * TCGen.eval a b TCGen.B = (c8863 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p47489 a b)) (p9960 a b)) (p52492 a b)) (p49356 a b)) (p12781 a b)) (p12783 a b)) (p48313 a b)) (p48315 a b)) (p52606 a b)) (p52608 a b)) (p52610 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p1655 a b)) (p46809 a b)) (p5006 a b)) (p46987 a b)) rfl
theorem p52613 : (c8863 a b) * TCGen.eval a b TCGen.b = (c9479 a b) := tc_inv a b (p52612 a b)
theorem p52614 : (c9475 a b) * TCGen.eval a b TCGen.a = (c9480 a b) := rfl
theorem p52615 : (c9480 a b) * TCGen.eval a b TCGen.A = (c9475 a b) := tc_inv a b (p52614 a b)
theorem p52616 : (c9480 a b) * TCGen.eval a b TCGen.b = (c9481 a b) := rfl
theorem p52617 : (c9481 a b) * TCGen.eval a b TCGen.B = (c9480 a b) := tc_inv a b (p52616 a b)
theorem p52618 : (c9481 a b) * TCGen.eval a b TCGen.A = (c7939 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p47489 a b)) (p9960 a b)) (p9958 a b)) (p52601 a b)) (p52614 a b)) (p52616 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c567 a b)) (p42672 a b)) (p9284 a b)) (p8402 a b)) (p29168 a b)) (p2571 a b)) (p9475 a b)) (p42772 a b)) (p44180 a b)) (p39046 a b)) rfl
theorem p52619 : (c7939 a b) * TCGen.eval a b TCGen.a = (c9481 a b) := tc_inv a b (p52618 a b)
theorem p52620 : (c1983 a b) * TCGen.eval a b TCGen.a = (c705 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p46534 a b)) (p30403 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1656 a b)) (p1654 a b)) (p8049 a b)) (p8047 a b)) (p42683 a b)) (p2108 a b)) (p2106 a b)) (p2104 a b)) rfl
theorem p52621 : (c705 a b) * TCGen.eval a b TCGen.A = (c1983 a b) := tc_inv a b (p52620 a b)
theorem p52622 : (c7156 a b) * TCGen.eval a b TCGen.a = (c9482 a b) := rfl
theorem p52623 : (c9482 a b) * TCGen.eval a b TCGen.A = (c7156 a b) := tc_inv a b (p52622 a b)
theorem p52624 : (c9482 a b) * TCGen.eval a b TCGen.B = (c9483 a b) := rfl
theorem p52625 : (c9483 a b) * TCGen.eval a b TCGen.b = (c9482 a b) := tc_inv a b (p52624 a b)
theorem p52626 : (c9483 a b) * TCGen.eval a b TCGen.a = (c9484 a b) := rfl
theorem p52628 : (c9484 a b) * TCGen.eval a b TCGen.a = (c9476 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p46534 a b)) (p5003 a b)) (p30405 a b)) (p52622 a b)) (p52624 a b)) (p52626 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p42749 a b)) (p9281 a b)) (p52597 a b)) (p52605 a b)) rfl
theorem p52629 : (c9476 a b) * TCGen.eval a b TCGen.A = (c9484 a b) := tc_inv a b (p52628 a b)
theorem p52630 : (c1239 a b) * TCGen.eval a b TCGen.a = (c1371 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p46534 a b)) (p5004 a b)) (p31000 a b)) (p3710 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1656 a b)) (p1654 a b)) (p8049 a b)) (p22404 a b)) (p48565 a b)) (p39587 a b)) (p45781 a b)) (p4116 a b)) (p4114 a b)) (p4112 a b)) rfl
theorem p52631 : (c1371 a b) * TCGen.eval a b TCGen.A = (c1239 a b) := tc_inv a b (p52630 a b)
theorem p52632 : (c1732 a b) * TCGen.eval a b TCGen.B = (c9485 a b) := rfl
theorem p52633 : (c9485 a b) * TCGen.eval a b TCGen.b = (c1732 a b) := tc_inv a b (p52632 a b)
theorem p52634 : (c9485 a b) * TCGen.eval a b TCGen.a = (c9486 a b) := rfl
theorem p52635 : (c9486 a b) * TCGen.eval a b TCGen.A = (c9485 a b) := tc_inv a b (p52634 a b)
theorem p52636 : (c9486 a b) * TCGen.eval a b TCGen.a = (c9487 a b) := rfl
theorem p52638 : (c9487 a b) * TCGen.eval a b TCGen.a = (c9488 a b) := rfl
theorem p52639 : (c9488 a b) * TCGen.eval a b TCGen.A = (c9487 a b) := tc_inv a b (p52638 a b)
theorem p52640 : (c9488 a b) * TCGen.eval a b TCGen.B = (c9489 a b) := rfl
theorem p52641 : (c9489 a b) * TCGen.eval a b TCGen.b = (c9488 a b) := tc_inv a b (p52640 a b)
theorem p52642 : (c9489 a b) * TCGen.eval a b TCGen.a = (c9474 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p46534 a b)) (p5004 a b)) (p5006 a b)) (p5008 a b)) (p42742 a b)) (p5380 a b)) (p52632 a b)) (p52634 a b)) (p52636 a b)) (p52638 a b)) (p52640 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p42749 a b)) (p9281 a b)) (p52597 a b)) rfl
theorem p52643 : (c9474 a b) * TCGen.eval a b TCGen.A = (c9489 a b) := tc_inv a b (p52642 a b)
theorem p52644 : (c704 a b) * TCGen.eval a b TCGen.a = (c8515 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p46534 a b)) (p30403 a b)) (p6155 a b)) (p6154 a b)) (p52620 a b)) (p2102 a b)) (p2100 a b)) (p2099 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p1659 a b)) (p46520 a b)) (p4780 a b)) (p4779 a b)) (p49486 a b)) rfl
theorem p52645 : (c704 a b) = (c8839 a b) := tc_col_i a b (p52644 a b) (p49482 a b) rfl
theorem p52646 : (c8839 a b) = (c704 a b) := tc_sym (p52645 a b)
theorem p52647 : (c704 a b) = (c8839 a b) := tc_sym (p52646 a b)
theorem p52648 : (c704 a b) * TCGen.eval a b TCGen.a = (c8515 a b) := tc_cong a b (p52647 a b) (p49483 a b) rfl
theorem p52649 : (c8515 a b) * TCGen.eval a b TCGen.A = (c704 a b) := tc_inv a b (p52648 a b)
theorem p52650 : (c704 a b) = (c8839 a b) := tc_sym (p52646 a b)
theorem p52651 : (c704 a b) * TCGen.eval a b TCGen.b = (c8838 a b) := tc_cong a b (p52650 a b) (p46898 a b) rfl
theorem p52652 : (c8838 a b) * TCGen.eval a b TCGen.B = (c704 a b) := tc_inv a b (p52651 a b)
theorem p52653 : (c5764 a b) * TCGen.eval a b TCGen.b = (c7810 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p46534 a b)) (p30403 a b)) (p6156 a b)) (p6158 a b)) (p37937 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1656 a b)) (p42672 a b)) (p47500 a b)) (p17016 a b)) (p44682 a b)) (p12491 a b)) (p26946 a b)) (p26948 a b)) (p40520 a b)) rfl
theorem p52654 : (c7810 a b) * TCGen.eval a b TCGen.B = (c5764 a b) := tc_inv a b (p52653 a b)
theorem p52655 : (c7156 a b) * TCGen.eval a b TCGen.B = (c9490 a b) := rfl
theorem p52656 : (c9490 a b) * TCGen.eval a b TCGen.b = (c7156 a b) := tc_inv a b (p52655 a b)
theorem p52657 : (c9490 a b) * TCGen.eval a b TCGen.A = (c9491 a b) := rfl
theorem p52658 : (c9491 a b) * TCGen.eval a b TCGen.a = (c9490 a b) := tc_inv a b (p52657 a b)
theorem p52659 : (c9491 a b) * TCGen.eval a b TCGen.a = (c8896 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p46534 a b)) (p5003 a b)) (p5001 a b)) (p5000 a b)) (p30405 a b)) (p52655 a b)) (p52657 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p43004 a b)) (p47254 a b)) (p6075 a b)) (p6074 a b)) (p6076 a b)) (p47238 a b)) rfl
theorem p52660 : (c9490 a b) = (c8896 a b) := tc_col a b rfl (p52658 a b) (p52659 a b)
theorem p52661 : (c8896 a b) = (c9490 a b) := tc_sym (p52660 a b)
theorem p52662 : (c9490 a b) = (c8896 a b) := tc_sym (p52661 a b)
theorem p52666 : (c8896 a b) = (c9490 a b) := tc_sym (p52662 a b)
theorem p52667 : (c8896 a b) * TCGen.eval a b TCGen.b = (c7156 a b) := tc_cong a b (p52666 a b) (p52656 a b) rfl
theorem p52668 : (c7156 a b) * TCGen.eval a b TCGen.B = (c8896 a b) := tc_inv a b (p52667 a b)
theorem p52669 : (c7407 a b) * TCGen.eval a b TCGen.b = (c9492 a b) := rfl
theorem p52670 : (c9492 a b) * TCGen.eval a b TCGen.B = (c7407 a b) := tc_inv a b (p52669 a b)
theorem p52671 : (c9492 a b) * TCGen.eval a b TCGen.a = (c8696 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p43004 a b)) (p1234 a b)) (p7341 a b)) (p51339 a b)) (p37925 a b)) (p37927 a b)) (p12458 a b)) (p32704 a b)) (p52669 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p42749 a b)) (p9281 a b)) (p32570 a b)) (p31778 a b)) (p45593 a b)) rfl
theorem p52673 : (c8329 a b) * TCGen.eval a b TCGen.A = (c9493 a b) := rfl
theorem p52674 : (c9493 a b) * TCGen.eval a b TCGen.a = (c8329 a b) := tc_inv a b (p52673 a b)
theorem p52675 : (c9493 a b) * TCGen.eval a b TCGen.B = (c9494 a b) := rfl
theorem p52677 : (c9494 a b) * TCGen.eval a b TCGen.a = (c9495 a b) := rfl
theorem p52679 : (c9495 a b) * TCGen.eval a b TCGen.b = (c9496 a b) := rfl
theorem p52681 : (c9496 a b) * TCGen.eval a b TCGen.A = (c9497 a b) := rfl
theorem p52683 : (c9497 a b) * TCGen.eval a b TCGen.B = (c7980 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p1657 a b)) (p43004 a b)) (p47254 a b)) (p47259 a b)) (p46937 a b)) (p51944 a b)) (p52673 a b)) (p52675 a b)) (p52677 a b)) (p52679 a b)) (p52681 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c568 a b)) (p42749 a b)) (p49727 a b)) (p49733 a b)) (p39726 a b)) rfl
theorem p52685 : (c1370 a b) * TCGen.eval a b TCGen.a = (c8705 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p46534 a b)) (p5004 a b)) (p31000 a b)) (p3710 a b)) (p52630 a b)) (p4110 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p1659 a b)) (p46520 a b)) (p4780 a b)) (p39037 a b)) (p45772 a b)) rfl
theorem p52686 : (c8705 a b) * TCGen.eval a b TCGen.A = (c1370 a b) := tc_inv a b (p52685 a b)
theorem p52687 : (c1984 a b) * TCGen.eval a b TCGen.A = (c9498 a b) := rfl
theorem p52688 : (c9498 a b) * TCGen.eval a b TCGen.a = (c1984 a b) := tc_inv a b (p52687 a b)
theorem p52690 : (c9194 a b) * TCGen.eval a b TCGen.a = (c9474 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p46534 a b)) (p5004 a b)) (p46808 a b)) (p42749 a b)) (p49727 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p1659 a b)) (p46520 a b)) (p4780 a b)) (p39034 a b)) (p11660 a b)) (p11676 a b)) (p38380 a b)) (p52523 a b)) (p9278 a b)) (p52597 a b)) rfl
theorem p52691 : (c9194 a b) = (c9489 a b) := tc_col_i a b (p52690 a b) (p52643 a b) rfl
theorem p52692 : (c9489 a b) = (c9194 a b) := tc_sym (p52691 a b)
theorem p52693 : (c9194 a b) = (c9489 a b) := tc_sym (p52692 a b)
theorem p52694 : (c9194 a b) * TCGen.eval a b TCGen.a = (c9474 a b) := tc_cong a b (p52693 a b) (p52642 a b) rfl
theorem p52696 : (c9194 a b) = (c9489 a b) := tc_sym (p52692 a b)
theorem p52697 : (c9195 a b) = (c9488 a b) := tc_col a b (p52696 a b) (p49729 a b) (p52641 a b)
theorem p52698 : (c9488 a b) = (c9195 a b) := tc_sym (p52697 a b)
theorem p52699 : (c9195 a b) = (c9488 a b) := tc_sym (p52698 a b)
theorem p52700 : (c9195 a b) * TCGen.eval a b TCGen.A = (c9487 a b) := tc_cong a b (p52699 a b) (p52639 a b) rfl
theorem p52701 : (c9487 a b) * TCGen.eval a b TCGen.a = (c9195 a b) := tc_inv a b (p52700 a b)
theorem p52702 : (c7223 a b) * TCGen.eval a b TCGen.a = (c4078 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p46534 a b)) (p5004 a b)) (p31000 a b)) (p3709 a b)) (p31001 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p1659 a b)) (p42933 a b)) (p1231 a b)) (p46169 a b)) (p12811 a b)) (p43834 a b)) (p14028 a b)) (p43837 a b)) (p12214 a b)) (p46831 a b)) rfl
theorem p52703 : (c7223 a b) = (c4077 a b) := tc_col_i a b (p52702 a b) (p13894 a b) rfl
theorem p52704 : (c4077 a b) = (c7223 a b) := tc_sym (p52703 a b)
theorem p52705 : (c7223 a b) = (c4077 a b) := tc_sym (p52704 a b)
theorem p52706 : (c4077 a b) = (c7223 a b) := tc_sym (p52705 a b)
theorem p52707 : (c7228 a b) = (c1237 a b) := tc_col a b (p52706 a b) (p46836 a b) (p31002 a b)
theorem p52708 : (c1237 a b) = (c7228 a b) := tc_sym (p52707 a b)
theorem p52709 : (c7228 a b) = (c1237 a b) := tc_sym (p52708 a b)
theorem p52710 : (c1237 a b) = (c7228 a b) := tc_sym (p52709 a b)
theorem p52711 : (c1237 a b) * TCGen.eval a b TCGen.a = (c4077 a b) := tc_cong a b (p52710 a b) (p46837 a b) rfl
theorem p52712 : (c4077 a b) * TCGen.eval a b TCGen.A = (c1237 a b) := tc_inv a b (p52711 a b)
theorem p52713 : (c1237 a b) = (c7228 a b) := tc_sym (p52709 a b)
theorem p52714 : (c1614 a b) = (c7227 a b) := tc_col a b (p52713 a b) (p30938 a b) (p31015 a b)
theorem p52715 : (c7227 a b) = (c1614 a b) := tc_sym (p52714 a b)
theorem p52716 : (c1614 a b) = (c7227 a b) := tc_sym (p52715 a b)
theorem p52717 : (c8863 a b) = (c1732 a b) := tc_col a b (p52716 a b) (p46987 a b) (p42748 a b)
theorem p52718 : (c1732 a b) = (c8863 a b) := tc_sym (p52717 a b)
theorem p52719 : (c8863 a b) = (c1732 a b) := tc_sym (p52718 a b)
theorem p52720 : (c1732 a b) = (c8863 a b) := tc_sym (p52719 a b)
theorem p52721 : (c1732 a b) * TCGen.eval a b TCGen.a = (c1614 a b) := tc_cong a b (p52720 a b) (p46986 a b) rfl
theorem p52722 : (c1614 a b) * TCGen.eval a b TCGen.A = (c1732 a b) := tc_inv a b (p52721 a b)
theorem p52723 : (c1732 a b) = (c8863 a b) := tc_sym (p52719 a b)
theorem p52724 : (c1731 a b) = (c8862 a b) := tc_col a b (p52723 a b) (p5381 a b) (p46985 a b)
theorem p52725 : (c8862 a b) = (c1731 a b) := tc_sym (p52724 a b)
theorem p52726 : (c1732 a b) = (c8863 a b) := tc_sym (p52719 a b)
theorem p52727 : (c1733 a b) = (c9479 a b) := tc_col a b (p52726 a b) (p5382 a b) (p52613 a b)
theorem p52728 : (c9479 a b) = (c1733 a b) := tc_sym (p52727 a b)
theorem p52729 : (c1731 a b) = (c8862 a b) := tc_sym (p52725 a b)
theorem p52730 : (c2402 a b) = (c8861 a b) := tc_col a b (p52729 a b) (p42744 a b) (p46983 a b)
theorem p52731 : (c8861 a b) = (c2402 a b) := tc_sym (p52730 a b)
theorem p52732 : (c1733 a b) = (c9479 a b) := tc_sym (p52728 a b)
theorem p52733 : (c1733 a b) * TCGen.eval a b TCGen.A = (c9478 a b) := tc_cong a b (p52732 a b) (p52611 a b) rfl
theorem p52734 : (c9478 a b) * TCGen.eval a b TCGen.a = (c1733 a b) := tc_inv a b (p52733 a b)
theorem p52735 : (c2402 a b) = (c8861 a b) := tc_sym (p52731 a b)
theorem p52736 : (c2402 a b) * TCGen.eval a b TCGen.A = (c8860 a b) := tc_cong a b (p52735 a b) (p46981 a b) rfl
theorem p52737 : (c8860 a b) * TCGen.eval a b TCGen.a = (c2402 a b) := tc_inv a b (p52736 a b)
theorem p52738 : (c705 a b) * TCGen.eval a b TCGen.B = (c9499 a b) := rfl
theorem p52739 : (c9499 a b) * TCGen.eval a b TCGen.b = (c705 a b) := tc_inv a b (p52738 a b)
theorem p52740 : (c9499 a b) * TCGen.eval a b TCGen.a = (c9500 a b) := rfl
theorem p52742 : (c9500 a b) * TCGen.eval a b TCGen.b = (c9501 a b) := rfl
theorem p52743 : (c9501 a b) * TCGen.eval a b TCGen.B = (c9500 a b) := tc_inv a b (p52742 a b)
theorem p52744 : (c9501 a b) * TCGen.eval a b TCGen.a = (c9502 a b) := rfl
theorem p52746 : (c9502 a b) * TCGen.eval a b TCGen.B = (c9503 a b) := rfl
theorem p52748 : (c9503 a b) * TCGen.eval a b TCGen.a = (c9504 a b) := rfl
theorem p52750 : (c9504 a b) * TCGen.eval a b TCGen.b = (c9505 a b) := rfl
theorem p52752 : (c9505 a b) * TCGen.eval a b TCGen.a = (c8857 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p46534 a b)) (p30403 a b)) (p52620 a b)) (p52738 a b)) (p52740 a b)) (p52742 a b)) (p52744 a b)) (p52746 a b)) (p52748 a b)) (p52750 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p43004 a b)) (p47254 a b)) (p47259 a b)) (p46553 a b)) (p46946 a b)) rfl
theorem p52753 : (c8857 a b) * TCGen.eval a b TCGen.A = (c9505 a b) := tc_inv a b (p52752 a b)
theorem p52754 : (c7156 a b) * TCGen.eval a b TCGen.b = (c9506 a b) := rfl
theorem p52756 : (c9506 a b) * TCGen.eval a b TCGen.b = (c9507 a b) := rfl
theorem p52758 : (c9507 a b) * TCGen.eval a b TCGen.b = (c9508 a b) := rfl
theorem p52759 : (c9508 a b) * TCGen.eval a b TCGen.B = (c9507 a b) := tc_inv a b (p52758 a b)
theorem p52760 : (c9508 a b) * TCGen.eval a b TCGen.a = (c9509 a b) := rfl
theorem p52761 : (c9509 a b) * TCGen.eval a b TCGen.A = (c9508 a b) := tc_inv a b (p52760 a b)
theorem p52762 : (c9509 a b) * TCGen.eval a b TCGen.b = (c7366 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p46534 a b)) (p30403 a b)) (p6156 a b)) (p30358 a b)) (p30405 a b)) (p52754 a b)) (p52756 a b)) (p52758 a b)) (p52760 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p1659 a b)) (p42933 a b)) (p1232 a b)) (p47254 a b)) (p47259 a b)) (p52035 a b)) rfl
theorem p52763 : (c7366 a b) * TCGen.eval a b TCGen.B = (c9509 a b) := tc_inv a b (p52762 a b)
theorem p52764 : (c9499 a b) * TCGen.eval a b TCGen.B = (c8838 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p46534 a b)) (p5003 a b)) (p30357 a b)) (p6157 a b)) (p52620 a b)) (p52738 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c569 a b)) (p43004 a b)) (p1233 a b)) (p42932 a b)) (p46520 a b)) (p4781 a b)) (p47483 a b)) (p44113 a b)) (p52649 a b)) (p52651 a b)) rfl
theorem p52765 : (c8838 a b) * TCGen.eval a b TCGen.b = (c9499 a b) := tc_inv a b (p52764 a b)
theorem p52766 : (c8896 a b) * TCGen.eval a b TCGen.B = (c9510 a b) := rfl
theorem p52767 : (c9510 a b) * TCGen.eval a b TCGen.b = (c8896 a b) := tc_inv a b (p52766 a b)
theorem p52769 : (c1567 a b) * TCGen.eval a b TCGen.a = (c9076 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1661 a b)) (p39035 a b)) (p4778 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p42933 a b)) (p1231 a b)) (p46169 a b)) (p12811 a b)) (p33143 a b)) (p48484 a b)) (p40968 a b)) (p48501 a b)) rfl
theorem p52770 : (c9076 a b) * TCGen.eval a b TCGen.A = (c1567 a b) := tc_inv a b (p52769 a b)
theorem p52771 : (c7365 a b) * TCGen.eval a b TCGen.a = (c1369 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1661 a b)) (p39035 a b)) (p39037 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1660 a b)) (p1658 a b)) (p46809 a b)) (p31000 a b)) (p52494 a b)) (p4112 a b)) (p4110 a b)) (p4108 a b)) rfl
theorem p52772 : (c1369 a b) * TCGen.eval a b TCGen.A = (c7365 a b) := tc_inv a b (p52771 a b)
theorem p52773 : (c9509 a b) * TCGen.eval a b TCGen.B = (c1951 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1661 a b)) (p11660 a b)) (p30273 a b)) (p23857 a b)) (p5498 a b)) (p5503 a b)) (p32489 a b)) (p52763 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1660 a b)) (p43004 a b)) (p47254 a b)) rfl
theorem p52774 : (c9509 a b) = (c1952 a b) := tc_col_i a b (p52773 a b) (p6076 a b) rfl
theorem p52775 : (c1952 a b) = (c9509 a b) := tc_sym (p52774 a b)
theorem p52776 : (c9509 a b) = (c1952 a b) := tc_sym (p52775 a b)
theorem p52777 : (c1952 a b) = (c9509 a b) := tc_sym (p52776 a b)
theorem p52778 : (c8896 a b) = (c9508 a b) := tc_col a b (p52777 a b) (p47238 a b) (p52761 a b)
theorem p52779 : (c9508 a b) = (c8896 a b) := tc_sym (p52778 a b)
theorem p52780 : (c1952 a b) = (c9509 a b) := tc_sym (p52776 a b)
theorem p52781 : (c8853 a b) = (c7366 a b) := tc_col a b (p52780 a b) (p47241 a b) (p52762 a b)
theorem p52782 : (c7366 a b) = (c8853 a b) := tc_sym (p52781 a b)
theorem p52783 : (c8853 a b) = (c7366 a b) := tc_sym (p52782 a b)
theorem p52784 : (c8896 a b) = (c9508 a b) := tc_sym (p52779 a b)
theorem p52785 : (c9510 a b) = (c9507 a b) := tc_col a b (p52784 a b) (p52766 a b) (p52759 a b)
theorem p52786 : (c9507 a b) = (c9510 a b) := tc_sym (p52785 a b)
theorem p52787 : (c9510 a b) = (c9507 a b) := tc_sym (p52786 a b)
theorem p52788 : (c7366 a b) = (c8853 a b) := tc_sym (p52783 a b)
theorem p52789 : (c7367 a b) = (c8897 a b) := tc_col a b (p52788 a b) (p32491 a b) (p47294 a b)
theorem p52790 : (c8897 a b) = (c7367 a b) := tc_sym (p52789 a b)
theorem p52791 : (c7366 a b) = (c8853 a b) := tc_sym (p52783 a b)
theorem p52792 : (c8792 a b) = (c8852 a b) := tc_col a b (p52791 a b) (p52034 a b) (p46934 a b)
theorem p52793 : (c8852 a b) = (c8792 a b) := tc_sym (p52792 a b)
theorem p52794 : (c7366 a b) = (c8853 a b) := tc_sym (p52783 a b)
theorem p52795 : (c7366 a b) * TCGen.eval a b TCGen.B = (c1952 a b) := tc_cong a b (p52794 a b) (p47242 a b) rfl
theorem p52796 : (c1952 a b) * TCGen.eval a b TCGen.b = (c7366 a b) := tc_inv a b (p52795 a b)
theorem p52797 : (c9507 a b) = (c9510 a b) := tc_sym (p52787 a b)
theorem p52798 : (c9507 a b) * TCGen.eval a b TCGen.b = (c8896 a b) := tc_cong a b (p52797 a b) (p52767 a b) rfl
theorem p52799 : (c8896 a b) * TCGen.eval a b TCGen.B = (c9507 a b) := tc_inv a b (p52798 a b)
theorem p52800 : (c7367 a b) = (c8897 a b) := tc_sym (p52790 a b)
theorem p52801 : (c8909 a b) = (c8898 a b) := tc_col a b (p52800 a b) (p52037 a b) (p47296 a b)
theorem p52802 : (c8898 a b) = (c8909 a b) := tc_sym (p52801 a b)
theorem p52803 : (c8909 a b) = (c8898 a b) := tc_sym (p52802 a b)
theorem p52804 : (c8792 a b) = (c8852 a b) := tc_sym (p52793 a b)
theorem p52805 : (c8527 a b) = (c8851 a b) := tc_col a b (p52804 a b) (p46553 a b) (p46932 a b)
theorem p52806 : (c8851 a b) = (c8527 a b) := tc_sym (p52805 a b)
theorem p52807 : (c8898 a b) = (c8909 a b) := tc_sym (p52803 a b)
theorem p52808 : (c8898 a b) * TCGen.eval a b TCGen.A = (c7367 a b) := tc_cong a b (p52807 a b) (p52038 a b) rfl
theorem p52810 : (c8898 a b) = (c8909 a b) := tc_sym (p52803 a b)
theorem p52811 : (c8898 a b) * TCGen.eval a b TCGen.B = (c8910 a b) := tc_cong a b (p52810 a b) (p47341 a b) rfl
theorem p52813 : (c8527 a b) = (c8851 a b) := tc_sym (p52806 a b)
theorem p52814 : (c8857 a b) = (c8850 a b) := tc_col a b (p52813 a b) (p46946 a b) (p46930 a b)
theorem p52815 : (c8850 a b) = (c8857 a b) := tc_sym (p52814 a b)
theorem p52816 : (c8857 a b) = (c8850 a b) := tc_sym (p52815 a b)
theorem p52817 : (c8850 a b) = (c8857 a b) := tc_sym (p52816 a b)
theorem p52818 : (c8850 a b) * TCGen.eval a b TCGen.A = (c9505 a b) := tc_cong a b (p52817 a b) (p52753 a b) rfl
theorem p52820 : (c8850 a b) = (c8857 a b) := tc_sym (p52816 a b)
theorem p52821 : (c8850 a b) * TCGen.eval a b TCGen.B = (c8527 a b) := tc_cong a b (p52820 a b) (p46947 a b) rfl
theorem p52822 : (c8527 a b) * TCGen.eval a b TCGen.b = (c8850 a b) := tc_inv a b (p52821 a b)
theorem p52823 : (c1571 a b) * TCGen.eval a b TCGen.a = (c9511 a b) := rfl
theorem p52824 : (c9511 a b) * TCGen.eval a b TCGen.A = (c1571 a b) := tc_inv a b (p52823 a b)
theorem p52825 : (c9511 a b) * TCGen.eval a b TCGen.a = (c9512 a b) := rfl
theorem p52826 : (c9512 a b) * TCGen.eval a b TCGen.A = (c9511 a b) := tc_inv a b (p52825 a b)
theorem p52827 : (c9512 a b) * TCGen.eval a b TCGen.b = (c9104 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1661 a b)) (p39035 a b)) (p4779 a b)) (p4781 a b)) (p4783 a b)) (p52823 a b)) (p52825 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p42933 a b)) (p1231 a b)) (p46169 a b)) (p12810 a b)) (p12808 a b)) (p22363 a b)) (p46739 a b)) (p49544 a b)) rfl
theorem p52828 : (c9104 a b) * TCGen.eval a b TCGen.B = (c9512 a b) := tc_inv a b (p52827 a b)
theorem p52829 : (c8483 a b) * TCGen.eval a b TCGen.a = (c703 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1661 a b)) (p39035 a b)) (p4779 a b)) (p49486 a b)) (p44115 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1660 a b)) (p1658 a b)) (p46809 a b)) (p5005 a b)) (p30403 a b)) (p6155 a b)) (p52496 a b)) (p2104 a b)) (p2102 a b)) (p2100 a b)) rfl
theorem p52830 : (c8483 a b) = (c7893 a b) := tc_col_i a b (p52829 a b) (p37753 a b) rfl
theorem p52831 : (c7893 a b) = (c8483 a b) := tc_sym (p52830 a b)
theorem p52832 : (c8483 a b) = (c7893 a b) := tc_sym (p52831 a b)
theorem p52833 : (c7893 a b) = (c8483 a b) := tc_sym (p52832 a b)
theorem p52834 : (c7893 a b) * TCGen.eval a b TCGen.A = (c8515 a b) := tc_cong a b (p52833 a b) (p44116 a b) rfl
theorem p52835 : (c8515 a b) * TCGen.eval a b TCGen.a = (c7893 a b) := tc_inv a b (p52834 a b)
theorem p52836 : (c7893 a b) = (c8483 a b) := tc_sym (p52832 a b)
theorem p52837 : (c7893 a b) * TCGen.eval a b TCGen.b = (c8469 a b) := tc_cong a b (p52836 a b) (p43903 a b) rfl
theorem p52838 : (c8469 a b) * TCGen.eval a b TCGen.B = (c7893 a b) := tc_inv a b (p52837 a b)
theorem p52839 : (c7893 a b) = (c8483 a b) := tc_sym (p52832 a b)
theorem p52840 : (c7892 a b) = (c7743 a b) := tc_col a b (p52839 a b) (p37751 a b) (p43904 a b)
theorem p52841 : (c7743 a b) = (c7892 a b) := tc_sym (p52840 a b)
theorem p52842 : (c7892 a b) = (c7743 a b) := tc_sym (p52841 a b)
theorem p52843 : (c7743 a b) = (c7892 a b) := tc_sym (p52842 a b)
theorem p52844 : (c7937 a b) = (c7891 a b) := tc_col a b (p52843 a b) (p39042 a b) (p37749 a b)
theorem p52845 : (c7891 a b) = (c7937 a b) := tc_sym (p52844 a b)
theorem p52846 : (c7937 a b) = (c7891 a b) := tc_sym (p52845 a b)
theorem p52847 : (c7743 a b) = (c7892 a b) := tc_sym (p52842 a b)
theorem p52848 : (c7743 a b) * TCGen.eval a b TCGen.b = (c7893 a b) := tc_cong a b (p52847 a b) (p37750 a b) rfl
theorem p52849 : (c7893 a b) * TCGen.eval a b TCGen.B = (c7743 a b) := tc_inv a b (p52848 a b)
theorem p52850 : (c7891 a b) = (c7937 a b) := tc_sym (p52846 a b)
theorem p52851 : (c7891 a b) * TCGen.eval a b TCGen.a = (c7743 a b) := tc_cong a b (p52850 a b) (p39041 a b) rfl
theorem p52852 : (c7743 a b) * TCGen.eval a b TCGen.A = (c7891 a b) := tc_inv a b (p52851 a b)
theorem p52853 : (c7891 a b) = (c7937 a b) := tc_sym (p52846 a b)
theorem p52854 : (c7891 a b) * TCGen.eval a b TCGen.A = (c5296 a b) := tc_cong a b (p52853 a b) (p44167 a b) rfl
theorem p52855 : (c5296 a b) * TCGen.eval a b TCGen.a = (c7891 a b) := tc_inv a b (p52854 a b)
theorem p52856 : (c7891 a b) = (c7937 a b) := tc_sym (p52846 a b)
theorem p52857 : (c7890 a b) = (c7939 a b) := tc_col a b (p52856 a b) (p37747 a b) (p39049 a b)
theorem p52858 : (c7939 a b) = (c7890 a b) := tc_sym (p52857 a b)
theorem p52859 : (c7891 a b) = (c7937 a b) := tc_sym (p52846 a b)
theorem p52860 : (c7891 a b) * TCGen.eval a b TCGen.B = (c7556 a b) := tc_cong a b (p52859 a b) (p39040 a b) rfl
theorem p52861 : (c7556 a b) * TCGen.eval a b TCGen.b = (c7891 a b) := tc_inv a b (p52860 a b)
theorem p52862 : (c7890 a b) = (c7939 a b) := tc_sym (p52858 a b)
theorem p52863 : (c7890 a b) * TCGen.eval a b TCGen.a = (c9481 a b) := tc_cong a b (p52862 a b) (p52619 a b) rfl
theorem p52864 : (c9481 a b) * TCGen.eval a b TCGen.A = (c7890 a b) := tc_inv a b (p52863 a b)
theorem p52865 : (c7890 a b) = (c7939 a b) := tc_sym (p52858 a b)
theorem p52866 : (c7890 a b) * TCGen.eval a b TCGen.b = (c7555 a b) := tc_cong a b (p52865 a b) (p39047 a b) rfl
theorem p52867 : (c7555 a b) * TCGen.eval a b TCGen.B = (c7890 a b) := tc_inv a b (p52866 a b)
theorem p52868 : (c9076 a b) * TCGen.eval a b TCGen.b = (c9513 a b) := rfl
theorem p52869 : (c9513 a b) * TCGen.eval a b TCGen.B = (c9076 a b) := tc_inv a b (p52868 a b)
theorem p52870 : (c9513 a b) * TCGen.eval a b TCGen.A = (c9514 a b) := rfl
theorem p52871 : (c9514 a b) * TCGen.eval a b TCGen.a = (c9513 a b) := tc_inv a b (p52870 a b)
theorem p52872 : (c9513 a b) * TCGen.eval a b TCGen.a = (c3136 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1661 a b)) (p39035 a b)) (p4778 a b)) (p4776 a b)) (p4775 a b)) (p52769 a b)) (p52868 a b)) (p52870 a b)) (p52871 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1661 a b)) (p11660 a b)) (p11676 a b)) (p38380 a b)) (p38379 a b)) (p10246 a b)) rfl
theorem p52873 : (c3136 a b) * TCGen.eval a b TCGen.A = (c9513 a b) := tc_inv a b (p52872 a b)
theorem p52874 : (c8636 a b) * TCGen.eval a b TCGen.a = (c8227 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p1661 a b)) (p39035 a b)) (p4778 a b)) (p39028 a b)) (p32236 a b)) (p32208 a b)) (p32210 a b)) (p47161 a b)) (p48555 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c570 a b)) (p42933 a b)) (p1232 a b)) (p47254 a b)) (p6075 a b)) (p47271 a b)) (p42048 a b)) rfl
theorem p52875 : (c8636 a b) = (c8892 a b) := tc_col_i a b (p52874 a b) (p47120 a b) rfl
theorem p52876 : (c8892 a b) = (c8636 a b) := tc_sym (p52875 a b)
theorem p52877 : (c8636 a b) = (c8892 a b) := tc_sym (p52876 a b)
theorem p52878 : (c8636 a b) * TCGen.eval a b TCGen.a = (c8227 a b) := tc_cong a b (p52877 a b) (p47121 a b) rfl
theorem p52879 : (c8227 a b) * TCGen.eval a b TCGen.A = (c8636 a b) := tc_inv a b (p52878 a b)
theorem p52880 : (c9511 a b) * TCGen.eval a b TCGen.b = (c4987 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p39035 a b)) (p4779 a b)) (p4781 a b)) (p4783 a b)) (p52823 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p11660 a b)) (p11676 a b)) (p38380 a b)) (p47580 a b)) (p6713 a b)) (p47564 a b)) rfl
theorem p52882 : (c8514 a b) * TCGen.eval a b TCGen.a = (c9515 a b) := rfl
theorem p52883 : (c9515 a b) * TCGen.eval a b TCGen.A = (c8514 a b) := tc_inv a b (p52882 a b)
theorem p52884 : (c9515 a b) * TCGen.eval a b TCGen.a = (c9516 a b) := rfl
theorem p52885 : (c9516 a b) * TCGen.eval a b TCGen.A = (c9515 a b) := tc_inv a b (p52884 a b)
theorem p52886 : (c9516 a b) * TCGen.eval a b TCGen.b = (c9392 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p39035 a b)) (p4779 a b)) (p4781 a b)) (p47483 a b)) (p52882 a b)) (p52884 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p11660 a b)) (p30273 a b)) (p30269 a b)) (p23802 a b)) (p23807 a b)) (p28781 a b)) (p5782 a b)) (p39043 a b)) (p51567 a b)) rfl
theorem p52887 : (c9392 a b) * TCGen.eval a b TCGen.B = (c9516 a b) := tc_inv a b (p52886 a b)
theorem p52888 : (c9516 a b) * TCGen.eval a b TCGen.B = (c9517 a b) := rfl
theorem p52889 : (c9517 a b) * TCGen.eval a b TCGen.b = (c9516 a b) := tc_inv a b (p52888 a b)
theorem p52890 : (c9517 a b) * TCGen.eval a b TCGen.B = (c7938 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p39035 a b)) (p4779 a b)) (p49486 a b)) (p44114 a b)) (p52882 a b)) (p52884 a b)) (p52888 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p1663 a b)) (p30276 a b)) (p30269 a b)) (p23802 a b)) (p28741 a b)) (p5784 a b)) (p5782 a b)) (p39043 a b)) rfl
theorem p52892 : (c9076 a b) * TCGen.eval a b TCGen.B = (c9518 a b) := rfl
theorem p52893 : (c9518 a b) * TCGen.eval a b TCGen.b = (c9076 a b) := tc_inv a b (p52892 a b)
theorem p52894 : (c9518 a b) * TCGen.eval a b TCGen.a = (c9519 a b) := rfl
theorem p52895 : (c9519 a b) * TCGen.eval a b TCGen.A = (c9518 a b) := tc_inv a b (p52894 a b)
theorem p52896 : (c9519 a b) * TCGen.eval a b TCGen.b = (c9520 a b) := rfl
theorem p52897 : (c9520 a b) * TCGen.eval a b TCGen.B = (c9519 a b) := tc_inv a b (p52896 a b)
theorem p52898 : (c9520 a b) * TCGen.eval a b TCGen.a = (c9521 a b) := rfl
theorem p52899 : (c9521 a b) * TCGen.eval a b TCGen.A = (c9520 a b) := tc_inv a b (p52898 a b)
theorem p52900 : (c9521 a b) * TCGen.eval a b TCGen.B = (c3665 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p39035 a b)) (p4778 a b)) (p52769 a b)) (p52892 a b)) (p52894 a b)) (p52896 a b)) (p52898 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p1663 a b)) (p32247 a b)) (p5227 a b)) (p5225 a b)) (p5223 a b)) (p13508 a b)) (p13521 a b)) (p13517 a b)) rfl
theorem p52901 : (c3665 a b) * TCGen.eval a b TCGen.b = (c9521 a b) := tc_inv a b (p52900 a b)
theorem p52902 : (c7165 a b) * TCGen.eval a b TCGen.A = (c9522 a b) := rfl
theorem p52903 : (c9522 a b) * TCGen.eval a b TCGen.a = (c7165 a b) := tc_inv a b (p52902 a b)
theorem p52904 : (c9522 a b) * TCGen.eval a b TCGen.b = (c9523 a b) := rfl
theorem p52905 : (c9523 a b) * TCGen.eval a b TCGen.B = (c9522 a b) := tc_inv a b (p52904 a b)
theorem p52906 : (c9523 a b) * TCGen.eval a b TCGen.a = (c9524 a b) := rfl
theorem p52907 : (c9524 a b) * TCGen.eval a b TCGen.A = (c9523 a b) := tc_inv a b (p52906 a b)
theorem p52908 : (c9524 a b) * TCGen.eval a b TCGen.b = (c9525 a b) := rfl
theorem p52909 : (c9525 a b) * TCGen.eval a b TCGen.B = (c9524 a b) := tc_inv a b (p52908 a b)
theorem p52910 : (c9525 a b) * TCGen.eval a b TCGen.A = (c9473 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p39035 a b)) (p4778 a b)) (p4776 a b)) (p21101 a b)) (p20065 a b)) (p30432 a b)) (p52902 a b)) (p52904 a b)) (p52906 a b)) (p52908 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p11660 a b)) (p9276 a b)) (p9278 a b)) (p52597 a b)) (p52595 a b)) rfl
theorem p52911 : (c9473 a b) * TCGen.eval a b TCGen.a = (c9525 a b) := tc_inv a b (p52910 a b)
theorem p52912 : (c9518 a b) * TCGen.eval a b TCGen.B = (c9526 a b) := rfl
theorem p52913 : (c9526 a b) * TCGen.eval a b TCGen.b = (c9518 a b) := tc_inv a b (p52912 a b)
theorem p52914 : (c9526 a b) * TCGen.eval a b TCGen.B = (c9513 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p39035 a b)) (p39037 a b)) (p32240 a b)) (p39029 a b)) (p52769 a b)) (p52892 a b)) (p52912 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c571 a b)) (p1663 a b)) (p30276 a b)) (p30272 a b)) (p11676 a b)) (p11678 a b)) (p10250 a b)) (p10243 a b)) (p52873 a b)) rfl
theorem p52915 : (c9513 a b) * TCGen.eval a b TCGen.b = (c9526 a b) := tc_inv a b (p52914 a b)
theorem p52916 : (c8380 a b) * TCGen.eval a b TCGen.a = (c1688 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c572 a b)) (p1665 a b)) (p5043 a b)) (p32259 a b)) (p5227 a b)) (p13903 a b)) (p43008 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c572 a b)) (p30276 a b)) (p30269 a b)) (p23802 a b)) (p23854 a b)) (p5499 a b)) (p30315 a b)) (p31846 a b)) (p50283 a b)) (p5436 a b)) rfl
theorem p52917 : (c8380 a b) = (c1735 a b) := tc_col_i a b (p52916 a b) (p5389 a b) rfl
theorem p52918 : (c1735 a b) = (c8380 a b) := tc_sym (p52917 a b)
theorem p52919 : (c8380 a b) = (c1735 a b) := tc_sym (p52918 a b)
theorem p52920 : (c1735 a b) = (c8380 a b) := tc_sym (p52919 a b)
theorem p52921 : (c1735 a b) * TCGen.eval a b TCGen.A = (c4082 a b) := tc_cong a b (p52920 a b) (p43009 a b) rfl
theorem p52922 : (c4082 a b) * TCGen.eval a b TCGen.a = (c1735 a b) := tc_inv a b (p52921 a b)
theorem p52923 : (c1735 a b) = (c8380 a b) := tc_sym (p52919 a b)
theorem p52924 : (c6836 a b) = (c8381 a b) := tc_col a b (p52923 a b) (p32299 a b) (p43010 a b)
theorem p52925 : (c8381 a b) = (c6836 a b) := tc_sym (p52924 a b)
theorem p52926 : (c6836 a b) = (c8381 a b) := tc_sym (p52925 a b)
theorem p52927 : (c6836 a b) * TCGen.eval a b TCGen.a = (c8364 a b) := tc_cong a b (p52926 a b) (p43012 a b) rfl
theorem p52928 : (c8364 a b) * TCGen.eval a b TCGen.A = (c6836 a b) := tc_inv a b (p52927 a b)
theorem p52929 : (c7803 a b) * TCGen.eval a b TCGen.B = (c5013 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c572 a b)) (p1665 a b)) (p5043 a b)) (p5041 a b)) (p10136 a b)) (p10682 a b)) (p5976 a b)) (p19202 a b)) (p20175 a b)) (p20168 a b)) (p6456 a b)) (p37364 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c572 a b)) (p30276 a b)) (p30272 a b)) (p11676 a b)) (p38380 a b)) rfl
theorem p52930 : (c5013 a b) * TCGen.eval a b TCGen.b = (c7803 a b) := tc_inv a b (p52929 a b)
theorem p52931 : (c9245 a b) * TCGen.eval a b TCGen.a = (c7303 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c572 a b)) (p1665 a b)) (p1027 a b)) (p1226 a b)) (p10034 a b)) (p10605 a b)) (p29227 a b)) (p36646 a b)) (p50300 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c572 a b)) (p30276 a b)) (p30269 a b)) (p11632 a b)) (p31685 a b)) (p11451 a b)) (p31702 a b)) (p31794 a b)) rfl
theorem p52933 : (c8218 a b) * TCGen.eval a b TCGen.A = (c8704 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c572 a b)) (p1665 a b)) (p1027 a b)) (p8216 a b)) (p8822 a b)) (p17916 a b)) (p5815 a b)) (p5817 a b)) (p20477 a b)) (p20460 a b)) (p42004 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c572 a b)) (p1664 a b)) (p39035 a b)) (p39037 a b)) (p45772 a b)) (p45770 a b)) rfl
theorem p52934 : (c8704 a b) * TCGen.eval a b TCGen.a = (c8218 a b) := tc_inv a b (p52933 a b)
theorem p52935 : (c6848 a b) * TCGen.eval a b TCGen.b = (c9527 a b) := rfl
theorem p52936 : (c9527 a b) * TCGen.eval a b TCGen.B = (c6848 a b) := tc_inv a b (p52935 a b)
theorem p52937 : (c9527 a b) * TCGen.eval a b TCGen.a = (c9528 a b) := rfl
theorem p52938 : (c9528 a b) * TCGen.eval a b TCGen.A = (c9527 a b) := tc_inv a b (p52937 a b)
theorem p52939 : (c9528 a b) * TCGen.eval a b TCGen.b = (c8060 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c573 a b)) (p7428 a b)) (p4118 a b)) (p31593 a b)) (p27508 a b)) (p27510 a b)) (p52935 a b)) (p52937 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c573 a b)) (p4376 a b)) (p44537 a b)) (p44535 a b)) (p44533 a b)) rfl
theorem p52940 : (c8060 a b) * TCGen.eval a b TCGen.B = (c9528 a b) := tc_inv a b (p52939 a b)
theorem p52941 : (c6847 a b) * TCGen.eval a b TCGen.B = (c9529 a b) := rfl
theorem p52942 : (c9529 a b) * TCGen.eval a b TCGen.b = (c6847 a b) := tc_inv a b (p52941 a b)
theorem p52943 : (c9529 a b) * TCGen.eval a b TCGen.B = (c9530 a b) := rfl
theorem p52944 : (c9530 a b) * TCGen.eval a b TCGen.b = (c9529 a b) := tc_inv a b (p52943 a b)
theorem p52945 : (c9530 a b) * TCGen.eval a b TCGen.a = (c9531 a b) := rfl
theorem p52946 : (c9531 a b) * TCGen.eval a b TCGen.A = (c9530 a b) := tc_inv a b (p52945 a b)
theorem p52947 : (c9531 a b) * TCGen.eval a b TCGen.B = (c9532 a b) := rfl
theorem p52948 : (c9532 a b) * TCGen.eval a b TCGen.b = (c9531 a b) := tc_inv a b (p52947 a b)
theorem p52949 : (c9532 a b) * TCGen.eval a b TCGen.B = (c8548 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c573 a b)) (p7428 a b)) (p7444 a b)) (p27506 a b)) (p27508 a b)) (p52941 a b)) (p52943 a b)) (p52945 a b)) (p52947 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c573 a b)) (p1669 a b)) (p52302 a b)) (p44535 a b)) rfl
theorem p52950 : (c8548 a b) * TCGen.eval a b TCGen.b = (c9532 a b) := tc_inv a b (p52949 a b)
theorem p52951 : (c7361 a b) * TCGen.eval a b TCGen.a = (c8497 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c573 a b)) (p7428 a b)) (p1634 a b)) (p1632 a b)) (p2313 a b)) (p3911 a b)) (p22173 a b)) (p22175 a b)) (p28429 a b)) (p36524 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c573 a b)) (p4376 a b)) (p44537 a b)) (p44535 a b)) (p52454 a b)) (p52305 a b)) (p52244 a b)) rfl
theorem p52952 : (c8497 a b) * TCGen.eval a b TCGen.A = (c7361 a b) := tc_inv a b (p52951 a b)
theorem p52953 : (c2199 a b) * TCGen.eval a b TCGen.A = (c7349 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c573 a b)) (p7428 a b)) (p4118 a b)) (p4116 a b)) (p52234 a b)) (p44746 a b)) (p22293 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c573 a b)) (p4376 a b)) (p4378 a b)) (p36859 a b)) (p29854 a b)) (p21747 a b)) (p21749 a b)) (p39447 a b)) (p32197 a b)) (p32195 a b)) rfl
theorem p52954 : (c7349 a b) * TCGen.eval a b TCGen.a = (c2199 a b) := tc_inv a b (p52953 a b)
theorem p52955 : (c9163 a b) * TCGen.eval a b TCGen.a = (c3881 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c573 a b)) (p7428 a b)) (p4118 a b)) (p4116 a b)) (p4114 a b)) (p52493 a b)) (p3709 a b)) (p3707 a b)) (p3705 a b)) (p2923 a b)) (p2925 a b)) (p30951 a b)) (p49436 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c573 a b)) (p1669 a b)) (p49764 a b)) (p49774 a b)) rfl
theorem p52956 : (c3881 a b) * TCGen.eval a b TCGen.A = (c9163 a b) := tc_inv a b (p52955 a b)
theorem p52963 : (c3882 a b) * TCGen.eval a b TCGen.B = (c9535 a b) := rfl
theorem p52964 : (c9535 a b) * TCGen.eval a b TCGen.b = (c3882 a b) := tc_inv a b (p52963 a b)
theorem p52965 : (c9535 a b) * TCGen.eval a b TCGen.a = (c9532 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p49764 a b)) (p49774 a b)) (p12827 a b)) (p52963 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p52302 a b)) (p44535 a b)) (p52950 a b)) rfl
theorem p52966 : (c9532 a b) * TCGen.eval a b TCGen.A = (c9535 a b) := tc_inv a b (p52965 a b)
theorem p52967 : (c4885 a b) * TCGen.eval a b TCGen.a = (c1463 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p49764 a b)) (p14043 a b)) (p52329 a b)) (p12824 a b)) (p52341 a b)) (p22322 a b)) (p31049 a b)) (p31051 a b)) (p16732 a b)) (path_step a b (path_step a b (path_nil a b (c574 a b)) (p1670 a b)) (p4376 a b)) rfl
theorem p52968 : (c4885 a b) = (c4881 a b) := tc_col_i a b (p52967 a b) (p36926 a b) rfl
theorem p52969 : (c4881 a b) = (c4885 a b) := tc_sym (p52968 a b)
theorem p52970 : (c4885 a b) = (c4881 a b) := tc_sym (p52969 a b)
theorem p52971 : (c4881 a b) = (c4885 a b) := tc_sym (p52970 a b)
theorem p52972 : (c1465 a b) = (c4884 a b) := tc_col a b (p52971 a b) (p36853 a b) (p16730 a b)
theorem p52973 : (c4884 a b) = (c1465 a b) := tc_sym (p52972 a b)
theorem p52974 : (c4881 a b) = (c4885 a b) := tc_sym (p52970 a b)
theorem p52975 : (c4990 a b) = (c4886 a b) := tc_col a b (p52974 a b) (p17037 a b) (p16731 a b)
theorem p52976 : (c4886 a b) = (c4990 a b) := tc_sym (p52975 a b)
theorem p52977 : (c4990 a b) = (c4886 a b) := tc_sym (p52976 a b)
theorem p52978 : (c1465 a b) = (c4884 a b) := tc_sym (p52973 a b)
theorem p52979 : (c9391 a b) = (c4883 a b) := tc_col a b (p52978 a b) (p51559 a b) (p16728 a b)
theorem p52980 : (c4883 a b) = (c9391 a b) := tc_sym (p52979 a b)
theorem p52981 : (c9391 a b) = (c4883 a b) := tc_sym (p52980 a b)
theorem p52982 : (c4886 a b) = (c4990 a b) := tc_sym (p52977 a b)
theorem p52983 : (c4991 a b) = (c5744 a b) := tc_col a b (p52982 a b) (p17038 a b) (p36932 a b)
theorem p52984 : (c5744 a b) = (c4991 a b) := tc_sym (p52983 a b)
theorem p52985 : (c4886 a b) = (c4990 a b) := tc_sym (p52977 a b)
theorem p52986 : (c4942 a b) = (c4989 a b) := tc_col a b (p52985 a b) (p16869 a b) (p17035 a b)
theorem p52987 : (c4989 a b) = (c4942 a b) := tc_sym (p52986 a b)
theorem p52988 : (c4886 a b) = (c4990 a b) := tc_sym (p52977 a b)
theorem p52989 : (c4886 a b) * TCGen.eval a b TCGen.b = (c4881 a b) := tc_cong a b (p52988 a b) (p17036 a b) rfl
theorem p52990 : (c4881 a b) * TCGen.eval a b TCGen.B = (c4886 a b) := tc_inv a b (p52989 a b)
theorem p52994 : (c4883 a b) = (c9391 a b) := tc_sym (p52981 a b)
theorem p52995 : (c4883 a b) * TCGen.eval a b TCGen.B = (c1465 a b) := tc_cong a b (p52994 a b) (p51560 a b) rfl
theorem p52996 : (c1465 a b) * TCGen.eval a b TCGen.b = (c4883 a b) := tc_inv a b (p52995 a b)
theorem p53000 : (c4991 a b) = (c5744 a b) := tc_sym (p52984 a b)
theorem p53001 : (c4991 a b) * TCGen.eval a b TCGen.B = (c5743 a b) := tc_cong a b (p53000 a b) (p23071 a b) rfl
theorem p53002 : (c5743 a b) * TCGen.eval a b TCGen.b = (c4991 a b) := tc_inv a b (p53001 a b)
theorem p53006 : (c4942 a b) = (c4989 a b) := tc_sym (p52987 a b)
theorem p53007 : (c4992 a b) = (c4988 a b) := tc_col a b (p53006 a b) (p17041 a b) (p17033 a b)
theorem p53008 : (c4988 a b) = (c4992 a b) := tc_sym (p53007 a b)
theorem p53009 : (c4992 a b) = (c4988 a b) := tc_sym (p53008 a b)
theorem p53010 : (c4988 a b) = (c4992 a b) := tc_sym (p53009 a b)
theorem p53011 : (c4988 a b) * TCGen.eval a b TCGen.b = (c4942 a b) := tc_cong a b (p53010 a b) (p17042 a b) rfl
theorem p53012 : (c4942 a b) * TCGen.eval a b TCGen.B = (c4988 a b) := tc_inv a b (p53011 a b)
theorem p53013 : (c2414 a b) * TCGen.eval a b TCGen.b = (c9536 a b) := rfl
theorem p53014 : (c9536 a b) * TCGen.eval a b TCGen.B = (c2414 a b) := tc_inv a b (p53013 a b)
theorem p53015 : (c9536 a b) * TCGen.eval a b TCGen.A = (c9537 a b) := rfl
theorem p53016 : (c9537 a b) * TCGen.eval a b TCGen.a = (c9536 a b) := tc_inv a b (p53015 a b)
theorem p53017 : (c9536 a b) * TCGen.eval a b TCGen.a = (c9538 a b) := rfl
theorem p53018 : (c9538 a b) * TCGen.eval a b TCGen.A = (c9536 a b) := tc_inv a b (p53017 a b)
theorem p53019 : (c9538 a b) * TCGen.eval a b TCGen.b = (c9163 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p49764 a b)) (p14042 a b)) (p48591 a b)) (p7936 a b)) (p7935 a b)) (p49790 a b)) (p53013 a b)) (p53015 a b)) (p53016 a b)) (p53017 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p49764 a b)) (p49774 a b)) (p52956 a b)) (p49434 a b)) (p49433 a b)) rfl
theorem p53020 : (c9163 a b) * TCGen.eval a b TCGen.B = (c9538 a b) := tc_inv a b (p53019 a b)
theorem p53021 : (c2422 a b) * TCGen.eval a b TCGen.a = (c7326 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p49764 a b)) (p14042 a b)) (p48591 a b)) (p7937 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p1670 a b)) (p4376 a b)) (p36926 a b)) (p36853 a b)) (p25454 a b)) (p36689 a b)) (p9451 a b)) (p9594 a b)) (p37298 a b)) (p31927 a b)) (p31925 a b)) rfl
theorem p53022 : (c7326 a b) * TCGen.eval a b TCGen.A = (c2422 a b) := tc_inv a b (p53021 a b)
theorem p53023 : (c8438 a b) * TCGen.eval a b TCGen.A = (c9539 a b) := rfl
theorem p53024 : (c9539 a b) * TCGen.eval a b TCGen.a = (c8438 a b) := tc_inv a b (p53023 a b)
theorem p53026 : (c9074 a b) * TCGen.eval a b TCGen.b = (c9540 a b) := rfl
theorem p53028 : (c9540 a b) * TCGen.eval a b TCGen.a = (c9541 a b) := rfl
theorem p53030 : (c9541 a b) * TCGen.eval a b TCGen.B = (c8079 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p49764 a b)) (p14043 a b)) (p14045 a b)) (p40706 a b)) (p40620 a b)) (p51360 a b)) (p44901 a b)) (p51385 a b)) (p51381 a b)) (p53026 a b)) (p53028 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p52302 a b)) (p44535 a b)) (p44533 a b)) (p49677 a b)) rfl
theorem p53031 : (c8079 a b) * TCGen.eval a b TCGen.b = (c9541 a b) := tc_inv a b (p53030 a b)
theorem p53032 : (c995 a b) * TCGen.eval a b TCGen.b = (c9542 a b) := rfl
theorem p53033 : (c9542 a b) * TCGen.eval a b TCGen.B = (c995 a b) := tc_inv a b (p53032 a b)
theorem p53034 : (c9542 a b) * TCGen.eval a b TCGen.A = (c9543 a b) := rfl
theorem p53036 : (c9543 a b) * TCGen.eval a b TCGen.b = (c8749 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p49764 a b)) (p14043 a b)) (p48611 a b)) (p2975 a b)) (p2977 a b)) (p53032 a b)) (p53034 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p1670 a b)) (p7428 a b)) (p7444 a b)) (p7440 a b)) (p3798 a b)) (p3664 a b)) (p3795 a b)) (p46248 a b)) rfl
theorem p53037 : (c8749 a b) * TCGen.eval a b TCGen.B = (c9543 a b) := tc_inv a b (p53036 a b)
theorem p53038 : (c9486 a b) * TCGen.eval a b TCGen.b = (c8530 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p49764 a b)) (p14043 a b)) (p48611 a b)) (p42708 a b)) (p51901 a b)) (p26012 a b)) (p11227 a b)) (p10945 a b)) (p3706 a b)) (p30938 a b)) (p52722 a b)) (p52632 a b)) (p52634 a b)) (path_step a b (path_step a b (path_nil a b (c574 a b)) (p52302 a b)) (p52294 a b)) rfl
theorem p53039 : (c9486 a b) = (c4973 a b) := tc_col_i a b (p53038 a b) (p44268 a b) rfl
theorem p53040 : (c4973 a b) = (c9486 a b) := tc_sym (p53039 a b)
theorem p53041 : (c9486 a b) = (c4973 a b) := tc_sym (p53040 a b)
theorem p53042 : (c4973 a b) = (c9486 a b) := tc_sym (p53041 a b)
theorem p53043 : (c2723 a b) = (c9487 a b) := tc_col a b (p53042 a b) (p31064 a b) (p52636 a b)
theorem p53044 : (c9487 a b) = (c2723 a b) := tc_sym (p53043 a b)
theorem p53045 : (c4973 a b) = (c9486 a b) := tc_sym (p53041 a b)
theorem p53046 : (c4973 a b) * TCGen.eval a b TCGen.A = (c9485 a b) := tc_cong a b (p53045 a b) (p52635 a b) rfl
theorem p53047 : (c9485 a b) * TCGen.eval a b TCGen.a = (c4973 a b) := tc_inv a b (p53046 a b)
theorem p53048 : (c2723 a b) = (c9487 a b) := tc_sym (p53044 a b)
theorem p53049 : (c2724 a b) = (c9195 a b) := tc_col a b (p53048 a b) (p9039 a b) (p52701 a b)
theorem p53050 : (c9195 a b) = (c2724 a b) := tc_sym (p53049 a b)
theorem p53051 : (c2724 a b) = (c9195 a b) := tc_sym (p53050 a b)
theorem p53052 : (c2724 a b) * TCGen.eval a b TCGen.b = (c2458 a b) := tc_cong a b (p53051 a b) (p49731 a b) rfl
theorem p53053 : (c2458 a b) * TCGen.eval a b TCGen.B = (c2724 a b) := tc_inv a b (p53052 a b)
theorem p53054 : (c2724 a b) = (c9195 a b) := tc_sym (p53050 a b)
theorem p53055 : (c2725 a b) = (c9194 a b) := tc_col a b (p53054 a b) (p9041 a b) (p49730 a b)
theorem p53056 : (c9194 a b) = (c2725 a b) := tc_sym (p53055 a b)
theorem p53057 : (c2725 a b) = (c9194 a b) := tc_sym (p53056 a b)
theorem p53058 : (c2726 a b) = (c9474 a b) := tc_col a b (p53057 a b) (p9043 a b) (p52694 a b)
theorem p53059 : (c9474 a b) = (c2726 a b) := tc_sym (p53058 a b)
theorem p53060 : (c2725 a b) = (c9194 a b) := tc_sym (p53056 a b)
theorem p53061 : (c2725 a b) * TCGen.eval a b TCGen.A = (c2816 a b) := tc_cong a b (p53060 a b) (p49728 a b) rfl
theorem p53062 : (c2816 a b) * TCGen.eval a b TCGen.a = (c2725 a b) := tc_inv a b (p53061 a b)
theorem p53063 : (c2725 a b) = (c9194 a b) := tc_sym (p53056 a b)
theorem p53064 : (c2725 a b) * TCGen.eval a b TCGen.B = (c7981 a b) := tc_cong a b (p53063 a b) (p49733 a b) rfl
theorem p53065 : (c7981 a b) * TCGen.eval a b TCGen.b = (c2725 a b) := tc_inv a b (p53064 a b)
theorem p53066 : (c2726 a b) = (c9474 a b) := tc_sym (p53059 a b)
theorem p53067 : (c2726 a b) * TCGen.eval a b TCGen.a = (c2815 a b) := tc_cong a b (p53066 a b) (p52596 a b) rfl
theorem p53068 : (c2815 a b) * TCGen.eval a b TCGen.A = (c2726 a b) := tc_inv a b (p53067 a b)
theorem p53069 : (c2726 a b) = (c9474 a b) := tc_sym (p53059 a b)
theorem p53070 : (c2727 a b) = (c9476 a b) := tc_col a b (p53069 a b) (p9045 a b) (p52605 a b)
theorem p53071 : (c9476 a b) = (c2727 a b) := tc_sym (p53070 a b)
theorem p53072 : (c2726 a b) = (c9474 a b) := tc_sym (p53059 a b)
theorem p53073 : (c2726 a b) * TCGen.eval a b TCGen.B = (c9473 a b) := tc_cong a b (p53072 a b) (p52595 a b) rfl
theorem p53074 : (c9473 a b) * TCGen.eval a b TCGen.b = (c2726 a b) := tc_inv a b (p53073 a b)
theorem p53075 : (c2727 a b) = (c9476 a b) := tc_sym (p53071 a b)
theorem p53076 : (c2727 a b) * TCGen.eval a b TCGen.A = (c9484 a b) := tc_cong a b (p53075 a b) (p52629 a b) rfl
theorem p53077 : (c9484 a b) * TCGen.eval a b TCGen.a = (c2727 a b) := tc_inv a b (p53076 a b)
theorem p53078 : (c2727 a b) = (c9476 a b) := tc_sym (p53071 a b)
theorem p53079 : (c2727 a b) * TCGen.eval a b TCGen.b = (c9472 a b) := tc_cong a b (p53078 a b) (p52603 a b) rfl
theorem p53080 : (c9472 a b) * TCGen.eval a b TCGen.B = (c2727 a b) := tc_inv a b (p53079 a b)
theorem p53081 : (c3150 a b) * TCGen.eval a b TCGen.b = (c9544 a b) := rfl
theorem p53082 : (c9544 a b) * TCGen.eval a b TCGen.B = (c3150 a b) := tc_inv a b (p53081 a b)
theorem p53083 : (c9544 a b) * TCGen.eval a b TCGen.b = (c9545 a b) := rfl
theorem p53084 : (c9545 a b) * TCGen.eval a b TCGen.B = (c9544 a b) := tc_inv a b (p53083 a b)
theorem p53085 : (c9545 a b) * TCGen.eval a b TCGen.a = (c9546 a b) := rfl
theorem p53087 : (c9546 a b) * TCGen.eval a b TCGen.b = (c9528 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p49764 a b)) (p14043 a b)) (p52329 a b)) (p12825 a b)) (p12827 a b)) (p43717 a b)) (p53081 a b)) (p53083 a b)) (p53085 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c574 a b)) (p1670 a b)) (p4376 a b)) (p44537 a b)) (p44535 a b)) (p44533 a b)) (p52940 a b)) rfl
theorem p53089 : (c9532 a b) * TCGen.eval a b TCGen.a = (c9547 a b) := rfl
theorem p53090 : (c9547 a b) * TCGen.eval a b TCGen.A = (c9532 a b) := tc_inv a b (p53089 a b)
theorem p53092 : (c9535 a b) * TCGen.eval a b TCGen.B = (c9548 a b) := rfl
theorem p53093 : (c9548 a b) * TCGen.eval a b TCGen.b = (c9535 a b) := tc_inv a b (p53092 a b)
theorem p53095 : (c7043 a b) * TCGen.eval a b TCGen.a = (c9549 a b) := rfl
theorem p53096 : (c9549 a b) * TCGen.eval a b TCGen.A = (c7043 a b) := tc_inv a b (p53095 a b)
theorem p53097 : (c9549 a b) * TCGen.eval a b TCGen.a = (c9044 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c575 a b)) (p1672 a b)) (p49764 a b)) (p49774 a b)) (p12827 a b)) (p52332 a b)) (p52334 a b)) (p53095 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c575 a b)) (p1673 a b)) (p49076 a b)) (p4796 a b)) (p49060 a b)) rfl
theorem p53098 : (c9044 a b) * TCGen.eval a b TCGen.A = (c9549 a b) := tc_inv a b (p53097 a b)
theorem p53099 : (c9535 a b) * TCGen.eval a b TCGen.A = (c9550 a b) := rfl
theorem p53100 : (c9550 a b) * TCGen.eval a b TCGen.a = (c9535 a b) := tc_inv a b (p53099 a b)
theorem p53102 : (c5520 a b) * TCGen.eval a b TCGen.a = (c9312 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c575 a b)) (p1672 a b)) (p52302 a b)) (p52294 a b)) (p44268 a b)) (p31064 a b)) (p21583 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c575 a b)) (p1673 a b)) (p49076 a b)) (p49105 a b)) (p20693 a b)) (p20695 a b)) (p43929 a b)) (p49163 a b)) (p51573 a b)) (p50759 a b)) rfl
theorem p53103 : (c9312 a b) * TCGen.eval a b TCGen.A = (c5520 a b) := tc_inv a b (p53102 a b)
theorem p53104 : (c9547 a b) * TCGen.eval a b TCGen.b = (c8194 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c575 a b)) (p1672 a b)) (p52302 a b)) (p44535 a b)) (p52950 a b)) (p53089 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c575 a b)) (p46863 a b)) (p1252 a b)) (p11136 a b)) (p11126 a b)) (p48182 a b)) (p22911 a b)) (p11460 a b)) (p11458 a b)) (p23012 a b)) (p41847 a b)) rfl
theorem p53105 : (c8194 a b) * TCGen.eval a b TCGen.B = (c9547 a b) := tc_inv a b (p53104 a b)
theorem p53106 : (c9044 a b) * TCGen.eval a b TCGen.a = (c9551 a b) := rfl
theorem p53108 : (c9551 a b) * TCGen.eval a b TCGen.a = (c9161 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c576 a b)) (p1675 a b)) (p48930 a b)) (p49060 a b)) (p53106 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c576 a b)) (p1674 a b)) (p48586 a b)) (p14041 a b)) (p49774 a b)) (p52956 a b)) (p49434 a b)) (p49432 a b)) rfl
theorem p53110 : (c9551 a b) * TCGen.eval a b TCGen.b = (c9552 a b) := rfl
theorem p53112 : (c9552 a b) * TCGen.eval a b TCGen.A = (c9553 a b) := rfl
theorem p53113 : (c9553 a b) * TCGen.eval a b TCGen.a = (c9552 a b) := tc_inv a b (p53112 a b)
theorem p53114 : (c9552 a b) * TCGen.eval a b TCGen.a = (c5020 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c576 a b)) (p1675 a b)) (p48930 a b)) (p49060 a b)) (p53098 a b)) (p53097 a b)) (p53106 a b)) (p53110 a b)) (p53112 a b)) (p53113 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c576 a b)) (p1675 a b)) (p49111 a b)) (p50238 a b)) (p26110 a b)) (p26109 a b)) (p40788 a b)) rfl
theorem p53115 : (c5020 a b) * TCGen.eval a b TCGen.A = (c9552 a b) := tc_inv a b (p53114 a b)
theorem p53116 : (c9108 a b) * TCGen.eval a b TCGen.a = (c6986 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c576 a b)) (p1675 a b)) (p48930 a b)) (p49060 a b)) (p50310 a b)) (p48944 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c576 a b)) (p1674 a b)) (p46863 a b)) (p11919 a b)) (p2992 a b)) (p2954 a b)) (p2999 a b)) (p11261 a b)) (p48788 a b)) (p11520 a b)) (p30706 a b)) rfl
theorem p53117 : (c9108 a b) = (c7415 a b) := tc_col_i a b (p53116 a b) (p43688 a b) rfl
theorem p53118 : (c7415 a b) = (c9108 a b) := tc_sym (p53117 a b)
theorem p53119 : (c9108 a b) = (c7415 a b) := tc_sym (p53118 a b)
theorem p53120 : (c7415 a b) = (c9108 a b) := tc_sym (p53119 a b)
theorem p53121 : (c8708 a b) = (c5145 a b) := tc_col a b (p53120 a b) (p45780 a b) (p48945 a b)
theorem p53122 : (c5145 a b) = (c8708 a b) := tc_sym (p53121 a b)
theorem p53123 : (c8708 a b) = (c5145 a b) := tc_sym (p53122 a b)
theorem p53124 : (c7415 a b) = (c9108 a b) := tc_sym (p53119 a b)
theorem p53125 : (c3776 a b) = (c9109 a b) := tc_col a b (p53124 a b) (p32726 a b) (p48946 a b)
theorem p53126 : (c9109 a b) = (c3776 a b) := tc_sym (p53125 a b)
theorem p53127 : (c5145 a b) = (c8708 a b) := tc_sym (p53123 a b)
theorem p53128 : (c5145 a b) * TCGen.eval a b TCGen.a = (c7415 a b) := tc_cong a b (p53127 a b) (p45779 a b) rfl
theorem p53129 : (c7415 a b) * TCGen.eval a b TCGen.A = (c5145 a b) := tc_inv a b (p53128 a b)
theorem p53130 : (c5145 a b) = (c8708 a b) := tc_sym (p53123 a b)
theorem p53131 : (c5144 a b) = (c9356 a b) := tc_col a b (p53130 a b) (p18143 a b) (p51228 a b)
theorem p53132 : (c9356 a b) = (c5144 a b) := tc_sym (p53131 a b)
theorem p53133 : (c5145 a b) = (c8708 a b) := tc_sym (p53123 a b)
theorem p53134 : (c9044 a b) = (c8707 a b) := tc_col a b (p53133 a b) (p50309 a b) (p45778 a b)
theorem p53135 : (c8707 a b) = (c9044 a b) := tc_sym (p53134 a b)
theorem p53136 : (c9044 a b) = (c8707 a b) := tc_sym (p53135 a b)
theorem p53137 : (c3776 a b) = (c9109 a b) := tc_sym (p53126 a b)
theorem p53138 : (c3789 a b) = (c9110 a b) := tc_col a b (p53137 a b) (p43642 a b) (p48948 a b)
theorem p53139 : (c9110 a b) = (c3789 a b) := tc_sym (p53138 a b)
theorem p53140 : (c5144 a b) = (c9356 a b) := tc_sym (p53132 a b)
theorem p53141 : (c5143 a b) = (c9357 a b) := tc_col a b (p53140 a b) (p18141 a b) (p51232 a b)
theorem p53142 : (c9357 a b) = (c5143 a b) := tc_sym (p53141 a b)
theorem p53143 : (c5144 a b) = (c9356 a b) := tc_sym (p53132 a b)
theorem p53144 : (c5144 a b) * TCGen.eval a b TCGen.B = (c9355 a b) := tc_cong a b (p53143 a b) (p51226 a b) rfl
theorem p53145 : (c9355 a b) * TCGen.eval a b TCGen.b = (c5144 a b) := tc_inv a b (p53144 a b)
theorem p53146 : (c8707 a b) = (c9044 a b) := tc_sym (p53136 a b)
theorem p53147 : (c8706 a b) = (c9551 a b) := tc_col a b (p53146 a b) (p45776 a b) (p53106 a b)
theorem p53148 : (c9551 a b) = (c8706 a b) := tc_sym (p53147 a b)
theorem p53149 : (c8707 a b) = (c9044 a b) := tc_sym (p53136 a b)
theorem p53150 : (c8707 a b) * TCGen.eval a b TCGen.A = (c9549 a b) := tc_cong a b (p53149 a b) (p53098 a b) rfl
theorem p53151 : (c9549 a b) * TCGen.eval a b TCGen.a = (c8707 a b) := tc_inv a b (p53150 a b)
theorem p53152 : (c8707 a b) = (c9044 a b) := tc_sym (p53136 a b)
theorem p53153 : (c8707 a b) * TCGen.eval a b TCGen.b = (c5145 a b) := tc_cong a b (p53152 a b) (p50310 a b) rfl
theorem p53154 : (c5145 a b) * TCGen.eval a b TCGen.B = (c8707 a b) := tc_inv a b (p53153 a b)
theorem p53155 : (c8707 a b) = (c9044 a b) := tc_sym (p53136 a b)
theorem p53156 : (c8707 a b) * TCGen.eval a b TCGen.B = (c1575 a b) := tc_cong a b (p53155 a b) (p49061 a b) rfl
theorem p53157 : (c1575 a b) * TCGen.eval a b TCGen.b = (c8707 a b) := tc_inv a b (p53156 a b)
theorem p53158 : (c3789 a b) = (c9110 a b) := tc_sym (p53139 a b)
theorem p53159 : (c3000 a b) = (c9111 a b) := tc_col a b (p53158 a b) (p40896 a b) (p48950 a b)
theorem p53160 : (c9111 a b) = (c3000 a b) := tc_sym (p53159 a b)
theorem p53161 : (c5143 a b) = (c9357 a b) := tc_sym (p53142 a b)
theorem p53162 : (c5339 a b) = (c9354 a b) := tc_col a b (p53161 a b) (p20470 a b) (p51230 a b)
theorem p53163 : (c9354 a b) = (c5339 a b) := tc_sym (p53162 a b)
theorem p53164 : (c8706 a b) = (c9551 a b) := tc_sym (p53148 a b)
theorem p53165 : (c8706 a b) * TCGen.eval a b TCGen.a = (c9161 a b) := tc_cong a b (p53164 a b) (p53108 a b) rfl
theorem p53166 : (c9161 a b) * TCGen.eval a b TCGen.A = (c8706 a b) := tc_inv a b (p53165 a b)
theorem p53167 : (c8706 a b) = (c9551 a b) := tc_sym (p53148 a b)
theorem p53168 : (c8706 a b) * TCGen.eval a b TCGen.b = (c9552 a b) := tc_cong a b (p53167 a b) (p53110 a b) rfl
theorem p53169 : (c9552 a b) * TCGen.eval a b TCGen.B = (c8706 a b) := tc_inv a b (p53168 a b)
theorem p53170 : (c3000 a b) = (c9111 a b) := tc_sym (p53160 a b)
theorem p53171 : (c2506 a b) = (c9112 a b) := tc_col a b (p53170 a b) (p20930 a b) (p48952 a b)
theorem p53172 : (c9112 a b) = (c2506 a b) := tc_sym (p53171 a b)
theorem p53173 : (c5339 a b) = (c9354 a b) := tc_sym (p53163 a b)
theorem p53174 : (c5340 a b) = (c9353 a b) := tc_col a b (p53173 a b) (p20472 a b) (p51222 a b)
theorem p53175 : (c9353 a b) = (c5340 a b) := tc_sym (p53174 a b)
theorem p53176 : (c5339 a b) = (c9354 a b) := tc_sym (p53163 a b)
theorem p53177 : (c5339 a b) * TCGen.eval a b TCGen.b = (c9355 a b) := tc_cong a b (p53176 a b) (p51223 a b) rfl
theorem p53178 : (c9355 a b) * TCGen.eval a b TCGen.B = (c5339 a b) := tc_inv a b (p53177 a b)
theorem p53179 : (c2506 a b) = (c9112 a b) := tc_sym (p53172 a b)
theorem p53180 : (c2505 a b) = (c9113 a b) := tc_col a b (p53179 a b) (p8196 a b) (p48954 a b)
theorem p53181 : (c9113 a b) = (c2505 a b) := tc_sym (p53180 a b)
theorem p53182 : (c5340 a b) = (c9353 a b) := tc_sym (p53175 a b)
theorem p53183 : (c5340 a b) * TCGen.eval a b TCGen.A = (c1080 a b) := tc_cong a b (p53182 a b) (p51220 a b) rfl
theorem p53184 : (c1080 a b) * TCGen.eval a b TCGen.a = (c5340 a b) := tc_inv a b (p53183 a b)
theorem p53185 : (c5340 a b) = (c9353 a b) := tc_sym (p53175 a b)
theorem p53186 : (c5340 a b) * TCGen.eval a b TCGen.b = (c9389 a b) := tc_cong a b (p53185 a b) (p51537 a b) rfl
theorem p53187 : (c9389 a b) * TCGen.eval a b TCGen.B = (c5340 a b) := tc_inv a b (p53186 a b)
theorem p53188 : (c2505 a b) = (c9113 a b) := tc_sym (p53181 a b)
theorem p53189 : (c2504 a b) = (c9114 a b) := tc_col a b (p53188 a b) (p8194 a b) (p48956 a b)
theorem p53190 : (c9114 a b) = (c2504 a b) := tc_sym (p53189 a b)
theorem p53191 : (c2504 a b) = (c9114 a b) := tc_sym (p53190 a b)
theorem p53192 : (c2503 a b) = (c9115 a b) := tc_col a b (p53191 a b) (p8192 a b) (p48958 a b)
theorem p53193 : (c9115 a b) = (c2503 a b) := tc_sym (p53192 a b)
theorem p53194 : (c2503 a b) = (c9115 a b) := tc_sym (p53193 a b)
theorem p53195 : (c2503 a b) * TCGen.eval a b TCGen.a = (c1179 a b) := tc_cong a b (p53194 a b) (p48960 a b) rfl
theorem p53196 : (c1179 a b) * TCGen.eval a b TCGen.A = (c2503 a b) := tc_inv a b (p53195 a b)
theorem p53197 : (c2503 a b) = (c9115 a b) := tc_sym (p53193 a b)
theorem p53198 : (c2502 a b) = (c9400 a b) := tc_col a b (p53197 a b) (p8190 a b) (p51612 a b)
theorem p53199 : (c9400 a b) = (c2502 a b) := tc_sym (p53198 a b)
theorem p53200 : (c2503 a b) = (c9115 a b) := tc_sym (p53193 a b)
theorem p53201 : (c2503 a b) * TCGen.eval a b TCGen.B = (c8720 a b) := tc_cong a b (p53200 a b) (p52476 a b) rfl
theorem p53202 : (c8720 a b) * TCGen.eval a b TCGen.b = (c2503 a b) := tc_inv a b (p53201 a b)
theorem p53203 : (c2502 a b) = (c9400 a b) := tc_sym (p53199 a b)
theorem p53204 : (c2502 a b) * TCGen.eval a b TCGen.A = (c9410 a b) := tc_cong a b (p53203 a b) (p51702 a b) rfl
theorem p53205 : (c9410 a b) * TCGen.eval a b TCGen.a = (c2502 a b) := tc_inv a b (p53204 a b)
theorem p53206 : (c1416 a b) * TCGen.eval a b TCGen.b = (c9554 a b) := rfl
theorem p53207 : (c9554 a b) * TCGen.eval a b TCGen.B = (c1416 a b) := tc_inv a b (p53206 a b)
theorem p53208 : (c9554 a b) * TCGen.eval a b TCGen.A = (c9555 a b) := rfl
theorem p53209 : (c9555 a b) * TCGen.eval a b TCGen.a = (c9554 a b) := tc_inv a b (p53208 a b)
theorem p53210 : (c9554 a b) * TCGen.eval a b TCGen.a = (c9556 a b) := rfl
theorem p53212 : (c9556 a b) * TCGen.eval a b TCGen.b = (c8045 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p48930 a b)) (p4795 a b)) (p7447 a b)) (p4246 a b)) (p4245 a b)) (p4247 a b)) (p53206 a b)) (p53208 a b)) (p53209 a b)) (p53210 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p48930 a b)) (p4794 a b)) (p40127 a b)) (p49064 a b)) (p49063 a b)) rfl
theorem p53213 : (c8045 a b) * TCGen.eval a b TCGen.B = (c9556 a b) := tc_inv a b (p53212 a b)
theorem p53214 : (c5390 a b) * TCGen.eval a b TCGen.a = (c5382 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p48930 a b)) (p4795 a b)) (p7447 a b)) (p49098 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p49111 a b)) (p50194 a b)) (p49684 a b)) (p49686 a b)) (p33488 a b)) (p32939 a b)) (p50559 a b)) (p16458 a b)) (p45248 a b)) (p20667 a b)) (p20669 a b)) rfl
theorem p53215 : (c5382 a b) * TCGen.eval a b TCGen.A = (c5390 a b) := tc_inv a b (p53214 a b)
theorem p53216 : (c7738 a b) * TCGen.eval a b TCGen.B = (c9549 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p48930 a b)) (p4795 a b)) (p49105 a b)) (p20693 a b)) (p20694 a b)) (p34292 a b)) (p34294 a b)) (p49144 a b)) (p49145 a b)) (p34296 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p48930 a b)) (p53157 a b)) (p53150 a b)) (p53096 a b)) (p53095 a b)) rfl
theorem p53217 : (c9549 a b) * TCGen.eval a b TCGen.b = (c7738 a b) := tc_inv a b (p53216 a b)
theorem p53218 : (c7738 a b) * TCGen.eval a b TCGen.a = (c9557 a b) := rfl
theorem p53219 : (c9557 a b) * TCGen.eval a b TCGen.A = (c7738 a b) := tc_inv a b (p53218 a b)
theorem p53220 : (c9557 a b) * TCGen.eval a b TCGen.b = (c9558 a b) := rfl
theorem p53221 : (c9558 a b) * TCGen.eval a b TCGen.B = (c9557 a b) := tc_inv a b (p53220 a b)
theorem p53222 : (c9558 a b) * TCGen.eval a b TCGen.A = (c9559 a b) := rfl
theorem p53223 : (c9559 a b) * TCGen.eval a b TCGen.a = (c9558 a b) := tc_inv a b (p53222 a b)
theorem p53224 : (c9559 a b) * TCGen.eval a b TCGen.b = (c9560 a b) := rfl
theorem p53225 : (c9560 a b) * TCGen.eval a b TCGen.B = (c9559 a b) := tc_inv a b (p53224 a b)
theorem p53226 : (c9560 a b) * TCGen.eval a b TCGen.a = (c9561 a b) := rfl
theorem p53227 : (c9561 a b) * TCGen.eval a b TCGen.A = (c9560 a b) := tc_inv a b (p53226 a b)
theorem p53228 : (c9561 a b) * TCGen.eval a b TCGen.b = (c8709 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p48930 a b)) (p53157 a b)) (p53150 a b)) (p53217 a b)) (p53218 a b)) (p53220 a b)) (p53222 a b)) (p53224 a b)) (p53226 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p49111 a b)) (p50214 a b)) (p50231 a b)) (p40981 a b)) (p43330 a b)) (p45783 a b)) rfl
theorem p53229 : (c8709 a b) * TCGen.eval a b TCGen.B = (c9561 a b) := tc_inv a b (p53228 a b)
theorem p53230 : (c9549 a b) * TCGen.eval a b TCGen.B = (c3712 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p48930 a b)) (p53157 a b)) (p53150 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p1677 a b)) (p20899 a b)) (p14047 a b)) (p48771 a b)) (p49202 a b)) (p52473 a b)) (p45895 a b)) (p45893 a b)) (p10424 a b)) (p10273 a b)) (p10398 a b)) (p32447 a b)) rfl
theorem p53231 : (c9549 a b) = (c9160 a b) := tc_col_i a b (p53230 a b) (p49427 a b) rfl
theorem p53232 : (c9160 a b) = (c9549 a b) := tc_sym (p53231 a b)
theorem p53233 : (c9549 a b) = (c9160 a b) := tc_sym (p53232 a b)
theorem p53234 : (c9160 a b) = (c9549 a b) := tc_sym (p53233 a b)
theorem p53235 : (c9160 a b) * TCGen.eval a b TCGen.a = (c8707 a b) := tc_cong a b (p53234 a b) (p53151 a b) rfl
theorem p53236 : (c8707 a b) * TCGen.eval a b TCGen.A = (c9160 a b) := tc_inv a b (p53235 a b)
theorem p53237 : (c9160 a b) = (c9549 a b) := tc_sym (p53233 a b)
theorem p53238 : (c9161 a b) = (c7043 a b) := tc_col a b (p53237 a b) (p49429 a b) (p53096 a b)
theorem p53239 : (c7043 a b) = (c9161 a b) := tc_sym (p53238 a b)
theorem p53240 : (c9161 a b) = (c7043 a b) := tc_sym (p53239 a b)
theorem p53241 : (c9160 a b) = (c9549 a b) := tc_sym (p53233 a b)
theorem p53242 : (c9160 a b) * TCGen.eval a b TCGen.b = (c7738 a b) := tc_cong a b (p53241 a b) (p53217 a b) rfl
theorem p53243 : (c7738 a b) * TCGen.eval a b TCGen.B = (c9160 a b) := tc_inv a b (p53242 a b)
theorem p53244 : (c7043 a b) = (c9161 a b) := tc_sym (p53240 a b)
theorem p53245 : (c7043 a b) * TCGen.eval a b TCGen.a = (c9160 a b) := tc_cong a b (p53244 a b) (p49430 a b) rfl
theorem p53246 : (c9160 a b) * TCGen.eval a b TCGen.A = (c7043 a b) := tc_inv a b (p53245 a b)
theorem p53247 : (c7043 a b) = (c9161 a b) := tc_sym (p53240 a b)
theorem p53248 : (c7043 a b) * TCGen.eval a b TCGen.A = (c8706 a b) := tc_cong a b (p53247 a b) (p53166 a b) rfl
theorem p53249 : (c8706 a b) * TCGen.eval a b TCGen.a = (c7043 a b) := tc_inv a b (p53248 a b)
theorem p53250 : (c7043 a b) = (c9161 a b) := tc_sym (p53240 a b)
theorem p53251 : (c7038 a b) = (c9162 a b) := tc_col a b (p53250 a b) (p52335 a b) (p49431 a b)
theorem p53252 : (c9162 a b) = (c7038 a b) := tc_sym (p53251 a b)
theorem p53253 : (c7038 a b) = (c9162 a b) := tc_sym (p53252 a b)
theorem p53254 : (c7038 a b) * TCGen.eval a b TCGen.a = (c9163 a b) := tc_cong a b (p53253 a b) (p49433 a b) rfl
theorem p53255 : (c9163 a b) * TCGen.eval a b TCGen.A = (c7038 a b) := tc_inv a b (p53254 a b)
theorem p53256 : (c978 a b) * TCGen.eval a b TCGen.B = (c9562 a b) := rfl
theorem p53257 : (c9562 a b) * TCGen.eval a b TCGen.b = (c978 a b) := tc_inv a b (p53256 a b)
theorem p53258 : (c9562 a b) * TCGen.eval a b TCGen.B = (c9563 a b) := rfl
theorem p53259 : (c9563 a b) * TCGen.eval a b TCGen.b = (c9562 a b) := tc_inv a b (p53258 a b)
theorem p53260 : (c9563 a b) * TCGen.eval a b TCGen.a = (c9564 a b) := rfl
theorem p53261 : (c9564 a b) * TCGen.eval a b TCGen.A = (c9563 a b) := tc_inv a b (p53260 a b)
theorem p53262 : (c9564 a b) * TCGen.eval a b TCGen.B = (c9565 a b) := rfl
theorem p53263 : (c9565 a b) * TCGen.eval a b TCGen.b = (c9564 a b) := tc_inv a b (p53262 a b)
theorem p53264 : (c9565 a b) * TCGen.eval a b TCGen.B = (c7206 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p48930 a b)) (p4794 a b)) (p20884 a b)) (p53154 a b)) (p45776 a b)) (p45774 a b)) (p53256 a b)) (p53258 a b)) (p53260 a b)) (p53262 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c577 a b)) (p1677 a b)) (p43552 a b)) (p50195 a b)) (p50238 a b)) (p51585 a b)) rfl
theorem p53265 : (c7206 a b) * TCGen.eval a b TCGen.b = (c9565 a b) := tc_inv a b (p53264 a b)
theorem p53266 : (c9552 a b) * TCGen.eval a b TCGen.b = (c9566 a b) := rfl
theorem p53267 : (c9566 a b) * TCGen.eval a b TCGen.B = (c9552 a b) := tc_inv a b (p53266 a b)
theorem p53269 : (c7340 a b) * TCGen.eval a b TCGen.a = (c5019 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p20899 a b)) (p14010 a b)) (p50272 a b)) (p31908 a b)) (p31910 a b)) (p32166 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p1678 a b)) (p49111 a b)) (p50238 a b)) (p40788 a b)) (p17110 a b)) rfl
theorem p53270 : (c5019 a b) * TCGen.eval a b TCGen.A = (c7340 a b) := tc_inv a b (p53269 a b)
theorem p53271 : (c5019 a b) * TCGen.eval a b TCGen.B = (c7206 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p20899 a b)) (p14047 a b)) (p50269 a b)) (p31908 a b)) (p3713 a b)) (p32169 a b)) (p53269 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p43552 a b)) (p50195 a b)) (p50238 a b)) (p51585 a b)) rfl
theorem p53272 : (c5019 a b) = (c9565 a b) := tc_col_i a b (p53271 a b) (p53265 a b) rfl
theorem p53273 : (c9565 a b) = (c5019 a b) := tc_sym (p53272 a b)
theorem p53274 : (c5019 a b) = (c9565 a b) := tc_sym (p53273 a b)
theorem p53275 : (c5020 a b) = (c9564 a b) := tc_col a b (p53274 a b) (p17109 a b) (p53263 a b)
theorem p53276 : (c9564 a b) = (c5020 a b) := tc_sym (p53275 a b)
theorem p53277 : (c5019 a b) = (c9565 a b) := tc_sym (p53273 a b)
theorem p53278 : (c5019 a b) * TCGen.eval a b TCGen.B = (c7206 a b) := tc_cong a b (p53277 a b) (p53264 a b) rfl
theorem p53279 : (c7206 a b) * TCGen.eval a b TCGen.b = (c5019 a b) := tc_inv a b (p53278 a b)
theorem p53280 : (c5020 a b) = (c9564 a b) := tc_sym (p53276 a b)
theorem p53281 : (c9552 a b) = (c9563 a b) := tc_col a b (p53280 a b) (p53115 a b) (p53261 a b)
theorem p53282 : (c9563 a b) = (c9552 a b) := tc_sym (p53281 a b)
theorem p53283 : (c9552 a b) = (c9563 a b) := tc_sym (p53282 a b)
theorem p53284 : (c9566 a b) = (c9562 a b) := tc_col a b (p53283 a b) (p53266 a b) (p53259 a b)
theorem p53285 : (c9562 a b) = (c9566 a b) := tc_sym (p53284 a b)
theorem p53286 : (c9566 a b) = (c9562 a b) := tc_sym (p53285 a b)
theorem p53287 : (c9562 a b) = (c9566 a b) := tc_sym (p53286 a b)
theorem p53288 : (c9562 a b) * TCGen.eval a b TCGen.B = (c9552 a b) := tc_cong a b (p53287 a b) (p53267 a b) rfl
theorem p53289 : (c9552 a b) * TCGen.eval a b TCGen.b = (c9562 a b) := tc_inv a b (p53288 a b)
theorem p53290 : (c9223 a b) * TCGen.eval a b TCGen.a = (c9567 a b) := rfl
theorem p53292 : (c9567 a b) * TCGen.eval a b TCGen.a = (c9221 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p20899 a b)) (p1396 a b)) (p13952 a b)) (p8365 a b)) (p8308 a b)) (p12350 a b)) (p12352 a b)) (p50027 a b)) (p53290 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p1678 a b)) (p49111 a b)) (p50238 a b)) (p26110 a b)) (p26108 a b)) (p50222 a b)) rfl
theorem p53294 : (c9217 a b) * TCGen.eval a b TCGen.a = (c9568 a b) := rfl
theorem p53295 : (c9568 a b) * TCGen.eval a b TCGen.A = (c9217 a b) := tc_inv a b (p53294 a b)
theorem p53296 : (c9568 a b) * TCGen.eval a b TCGen.a = (c9215 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p20899 a b)) (p1396 a b)) (p1394 a b)) (p8306 a b)) (p8308 a b)) (p12350 a b)) (p43556 a b)) (p50013 a b)) (p53294 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p43552 a b)) (p50195 a b)) (p50238 a b)) (p26110 a b)) (p50216 a b)) (p50006 a b)) rfl
theorem p53298 : (c9521 a b) * TCGen.eval a b TCGen.a = (c9569 a b) := rfl
theorem p53299 : (c9569 a b) * TCGen.eval a b TCGen.A = (c9521 a b) := tc_inv a b (p53298 a b)
theorem p53300 : (c9569 a b) * TCGen.eval a b TCGen.b = (c9570 a b) := rfl
theorem p53302 : (c9570 a b) * TCGen.eval a b TCGen.A = (c9556 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p20899 a b)) (p14010 a b)) (p14008 a b)) (p43245 a b)) (p5547 a b)) (p5549 a b)) (p13517 a b)) (p52901 a b)) (p53298 a b)) (p53300 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p1678 a b)) (p48930 a b)) (p4794 a b)) (p40127 a b)) (p53213 a b)) rfl
theorem p53303 : (c9556 a b) * TCGen.eval a b TCGen.a = (c9570 a b) := tc_inv a b (p53302 a b)
theorem p53304 : (c8736 a b) * TCGen.eval a b TCGen.B = (c9323 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p20899 a b)) (p14010 a b)) (p14008 a b)) (p43323 a b)) (p43321 a b)) (p14773 a b)) (p45800 a b)) (p10414 a b)) (p10273 a b)) (p10275 a b)) (p46091 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c578 a b)) (p43552 a b)) (p43554 a b)) (p50285 a b)) (p50904 a b)) rfl
theorem p53305 : (c9323 a b) * TCGen.eval a b TCGen.b = (c8736 a b) := tc_inv a b (p53304 a b)
theorem p53306 : (c1730 a b) * TCGen.eval a b TCGen.a = (c9571 a b) := rfl
theorem p53307 : (c9571 a b) * TCGen.eval a b TCGen.A = (c1730 a b) := tc_inv a b (p53306 a b)
theorem p53308 : (c9571 a b) * TCGen.eval a b TCGen.a = (c9572 a b) := rfl
theorem p53309 : (c9572 a b) * TCGen.eval a b TCGen.A = (c9571 a b) := tc_inv a b (p53308 a b)
theorem p53310 : (c9572 a b) * TCGen.eval a b TCGen.b = (c9573 a b) := rfl
theorem p53311 : (c9573 a b) * TCGen.eval a b TCGen.B = (c9572 a b) := tc_inv a b (p53310 a b)
theorem p53312 : (c9573 a b) * TCGen.eval a b TCGen.a = (c4264 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c579 a b)) (p1683 a b)) (p19437 a b)) (p30751 a b)) (p3011 a b)) (p30765 a b)) (p53306 a b)) (p53308 a b)) (p53310 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c579 a b)) (p4725 a b)) (p19515 a b)) (p3742 a b)) (p22828 a b)) (p22838 a b)) (p13898 a b)) (p22840 a b)) rfl
theorem p53313 : (c4264 a b) * TCGen.eval a b TCGen.A = (c9573 a b) := tc_inv a b (p53312 a b)
theorem p53314 : (c9571 a b) * TCGen.eval a b TCGen.b = (c9574 a b) := rfl
theorem p53315 : (c9574 a b) * TCGen.eval a b TCGen.B = (c9571 a b) := tc_inv a b (p53314 a b)
theorem p53316 : (c9574 a b) * TCGen.eval a b TCGen.a = (c2426 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c580 a b)) (p19437 a b)) (p30751 a b)) (p3011 a b)) (p30765 a b)) (p53306 a b)) (p53314 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c580 a b)) (p19446 a b)) (p19116 a b)) (p26906 a b)) (p40556 a b)) (p7950 a b)) rfl
theorem p53317 : (c2426 a b) * TCGen.eval a b TCGen.A = (c9574 a b) := tc_inv a b (p53316 a b)
theorem p53318 : (c9568 a b) * TCGen.eval a b TCGen.b = (c7791 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c585 a b)) (p2729 a b)) (p2834 a b)) (p2836 a b)) (p7770 a b)) (p2474 a b)) (p2476 a b)) (p49169 a b)) (p50013 a b)) (p53294 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c585 a b)) (p2913 a b)) (p2915 a b)) (p31058 a b)) (p36853 a b)) (p52996 a b)) (p37323 a b)) rfl
theorem p53319 : (c9568 a b) = (c7809 a b) := tc_col_i a b (p53318 a b) (p37378 a b) rfl
theorem p53320 : (c7809 a b) = (c9568 a b) := tc_sym (p53319 a b)
theorem p53321 : (c9568 a b) = (c7809 a b) := tc_sym (p53320 a b)
theorem p53322 : (c7809 a b) = (c9568 a b) := tc_sym (p53321 a b)
theorem p53323 : (c7808 a b) = (c9215 a b) := tc_col a b (p53322 a b) (p37376 a b) (p53296 a b)
theorem p53324 : (c9215 a b) = (c7808 a b) := tc_sym (p53323 a b)
theorem p53325 : (c7809 a b) = (c9568 a b) := tc_sym (p53321 a b)
theorem p53326 : (c7809 a b) * TCGen.eval a b TCGen.A = (c9217 a b) := tc_cong a b (p53325 a b) (p53295 a b) rfl
theorem p53327 : (c9217 a b) * TCGen.eval a b TCGen.a = (c7809 a b) := tc_inv a b (p53326 a b)
theorem p53328 : (c7808 a b) = (c9215 a b) := tc_sym (p53324 a b)
theorem p53329 : (c7808 a b) * TCGen.eval a b TCGen.a = (c9216 a b) := tc_cong a b (p53328 a b) (p50008 a b) rfl
theorem p53330 : (c9216 a b) * TCGen.eval a b TCGen.A = (c7808 a b) := tc_inv a b (p53329 a b)
theorem p53331 : (c7808 a b) = (c9215 a b) := tc_sym (p53324 a b)
theorem p53332 : (c7807 a b) = (c9214 a b) := tc_col a b (p53331 a b) (p37374 a b) (p50007 a b)
theorem p53333 : (c9214 a b) = (c7807 a b) := tc_sym (p53332 a b)
theorem p53334 : (c7807 a b) = (c9214 a b) := tc_sym (p53333 a b)
theorem p53335 : (c7807 a b) * TCGen.eval a b TCGen.B = (c6497 a b) := tc_cong a b (p53334 a b) (p50217 a b) rfl
theorem p53336 : (c6497 a b) * TCGen.eval a b TCGen.b = (c7807 a b) := tc_inv a b (p53335 a b)
theorem p53337 : (c6159 a b) * TCGen.eval a b TCGen.a = (c9575 a b) := rfl
theorem p53338 : (c9575 a b) * TCGen.eval a b TCGen.A = (c6159 a b) := tc_inv a b (p53337 a b)
theorem p53339 : (c9575 a b) * TCGen.eval a b TCGen.a = (c4202 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c590 a b)) (p1749 a b)) (p1964 a b)) (p6160 a b)) (p11973 a b)) (p6470 a b)) (p24518 a b)) (p53337 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c590 a b)) (p6430 a b)) (p6426 a b)) (p14393 a b)) (p14391 a b)) rfl
theorem p53340 : (c4202 a b) * TCGen.eval a b TCGen.A = (c9575 a b) := tc_inv a b (p53339 a b)
theorem p53341 : (c1482 a b) * TCGen.eval a b TCGen.a = (c9576 a b) := rfl
theorem p53342 : (c9576 a b) * TCGen.eval a b TCGen.A = (c1482 a b) := tc_inv a b (p53341 a b)
theorem p53343 : (c9576 a b) * TCGen.eval a b TCGen.a = (c4300 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c590 a b)) (p1749 a b)) (p1964 a b)) (p6247 a b)) (p22213 a b)) (p4606 a b)) (p4616 a b)) (p4477 a b)) (p4479 a b)) (p53341 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c590 a b)) (p6430 a b)) (p6426 a b)) (p14393 a b)) (p25289 a b)) (p14186 a b)) (p14726 a b)) rfl
theorem p53344 : (c4300 a b) * TCGen.eval a b TCGen.A = (c9576 a b) := tc_inv a b (p53343 a b)
theorem p53345 : (c5798 a b) * TCGen.eval a b TCGen.a = (c9577 a b) := rfl
theorem p53346 : (c9577 a b) * TCGen.eval a b TCGen.A = (c5798 a b) := tc_inv a b (p53345 a b)
theorem p53347 : (c9577 a b) * TCGen.eval a b TCGen.b = (c9578 a b) := rfl
theorem p53349 : (c9578 a b) * TCGen.eval a b TCGen.b = (c9579 a b) := rfl
theorem p53351 : (c9579 a b) * TCGen.eval a b TCGen.a = (c4311 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c590 a b)) (p1749 a b)) (p1964 a b)) (p6160 a b)) (p22955 a b)) (p23225 a b)) (p53345 a b)) (p53347 a b)) (p53349 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c590 a b)) (p6430 a b)) (p1955 a b)) (p14175 a b)) (p14235 a b)) (p14511 a b)) (p19989 a b)) (p19985 a b)) rfl
theorem p53352 : (c4311 a b) * TCGen.eval a b TCGen.A = (c9579 a b) := tc_inv a b (p53351 a b)
theorem p53353 : (c9577 a b) * TCGen.eval a b TCGen.B = (c9580 a b) := rfl
theorem p53354 : (c9580 a b) * TCGen.eval a b TCGen.b = (c9577 a b) := tc_inv a b (p53353 a b)
theorem p53355 : (c9580 a b) * TCGen.eval a b TCGen.B = (c9579 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c590 a b)) (p1749 a b)) (p1964 a b)) (p6535 a b)) (p22838 a b)) (p23225 a b)) (p53345 a b)) (p53353 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c590 a b)) (p1748 a b)) (p251 a b)) (p14175 a b)) (p14235 a b)) (p19980 a b)) (p10627 a b)) (p19985 a b)) (p53352 a b)) rfl
theorem p53356 : (c9579 a b) * TCGen.eval a b TCGen.b = (c9580 a b) := tc_inv a b (p53355 a b)
theorem p53357 : (c6367 a b) * TCGen.eval a b TCGen.a = (c9581 a b) := rfl
theorem p53359 : (c9581 a b) * TCGen.eval a b TCGen.a = (c922 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c591 a b)) (p1753 a b)) (p1755 a b)) (p16316 a b)) (p16349 a b)) (p25344 a b)) (p25346 a b)) (p53357 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c591 a b)) (p1996 a b)) (p1986 a b)) (p2760 a b)) (p2758 a b)) rfl
theorem p53360 : (c922 a b) * TCGen.eval a b TCGen.A = (c9581 a b) := tc_inv a b (p53359 a b)
theorem p53361 : (c8021 a b) * TCGen.eval a b TCGen.a = (c613 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c591 a b)) (p1753 a b)) (p1755 a b)) (p13709 a b)) (p19221 a b)) (p4713 a b)) (p35876 a b)) (p39619 a b)) (p14909 a b)) (p39626 a b)) (p28363 a b)) (p28359 a b)) (p2012 a b)) (p1864 a b)) (p39908 a b)) (path_step a b (path_nil a b (c591 a b)) (p1996 a b)) rfl
theorem p53362 : (c8021 a b) = (c666 a b) := tc_col_i a b (p53361 a b) (p1986 a b) rfl
theorem p53363 : (c666 a b) = (c8021 a b) := tc_sym (p53362 a b)
theorem p53364 : (c8021 a b) = (c666 a b) := tc_sym (p53363 a b)
theorem p53365 : (c666 a b) = (c8021 a b) := tc_sym (p53364 a b)
theorem p53366 : (c923 a b) = (c615 a b) := tc_col a b (p53365 a b) (p2760 a b) (p39909 a b)
theorem p53367 : (c615 a b) = (c923 a b) := tc_sym (p53366 a b)
theorem p53368 : (c923 a b) = (c615 a b) := tc_sym (p53367 a b)
theorem p53369 : (c666 a b) = (c8021 a b) := tc_sym (p53364 a b)
theorem p53370 : (c4043 a b) = (c8022 a b) := tc_col a b (p53369 a b) (p13386 a b) (p39910 a b)
theorem p53371 : (c8022 a b) = (c4043 a b) := tc_sym (p53370 a b)
theorem p53372 : (c615 a b) = (c923 a b) := tc_sym (p53368 a b)
theorem p53373 : (c615 a b) * TCGen.eval a b TCGen.a = (c666 a b) := tc_cong a b (p53372 a b) (p2759 a b) rfl
theorem p53374 : (c666 a b) * TCGen.eval a b TCGen.A = (c615 a b) := tc_inv a b (p53373 a b)
theorem p53375 : (c615 a b) = (c923 a b) := tc_sym (p53368 a b)
theorem p53376 : (c614 a b) = (c5633 a b) := tc_col a b (p53375 a b) (p1865 a b) (p21987 a b)
theorem p53377 : (c5633 a b) = (c614 a b) := tc_sym (p53376 a b)
theorem p53378 : (c615 a b) = (c923 a b) := tc_sym (p53368 a b)
theorem p53379 : (c616 a b) = (c931 a b) := tc_col a b (p53378 a b) (p1866 a b) (p2788 a b)
theorem p53380 : (c931 a b) = (c616 a b) := tc_sym (p53379 a b)
theorem p53381 : (c615 a b) = (c923 a b) := tc_sym (p53368 a b)
theorem p53382 : (c627 a b) = (c922 a b) := tc_col a b (p53381 a b) (p2001 a b) (p2758 a b)
theorem p53383 : (c922 a b) = (c627 a b) := tc_sym (p53382 a b)
theorem p53384 : (c4043 a b) = (c8022 a b) := tc_sym (p53371 a b)
theorem p53385 : (c5616 a b) = (c8023 a b) := tc_col a b (p53384 a b) (p21938 a b) (p39912 a b)
theorem p53386 : (c8023 a b) = (c5616 a b) := tc_sym (p53385 a b)
theorem p53387 : (c614 a b) = (c5633 a b) := tc_sym (p53377 a b)
theorem p53388 : (c667 a b) = (c5632 a b) := tc_col a b (p53387 a b) (p2003 a b) (p21985 a b)
theorem p53389 : (c5632 a b) = (c667 a b) := tc_sym (p53388 a b)
theorem p53390 : (c616 a b) = (c931 a b) := tc_sym (p53380 a b)
theorem p53391 : (c5574 a b) = (c5491 a b) := tc_col a b (p53390 a b) (p21785 a b) (p21446 a b)
theorem p53392 : (c5491 a b) = (c5574 a b) := tc_sym (p53391 a b)
theorem p53393 : (c5574 a b) = (c5491 a b) := tc_sym (p53392 a b)
theorem p53397 : (c616 a b) = (c931 a b) := tc_sym (p53380 a b)
theorem p53398 : (c617 a b) = (c921 a b) := tc_col a b (p53397 a b) (p1868 a b) (p2875 a b)
theorem p53399 : (c921 a b) = (c617 a b) := tc_sym (p53398 a b)
theorem p53400 : (c627 a b) = (c922 a b) := tc_sym (p53383 a b)
theorem p53401 : (c627 a b) * TCGen.eval a b TCGen.A = (c9581 a b) := tc_cong a b (p53400 a b) (p53360 a b) rfl
theorem p53402 : (c9581 a b) * TCGen.eval a b TCGen.a = (c627 a b) := tc_inv a b (p53401 a b)
theorem p53403 : (c5616 a b) = (c8023 a b) := tc_sym (p53386 a b)
theorem p53404 : (c5616 a b) * TCGen.eval a b TCGen.a = (c5610 a b) := tc_cong a b (p53403 a b) (p39914 a b) rfl
theorem p53405 : (c5610 a b) * TCGen.eval a b TCGen.A = (c5616 a b) := tc_inv a b (p53404 a b)
theorem p53406 : (c667 a b) = (c5632 a b) := tc_sym (p53389 a b)
theorem p53407 : (c5581 a b) = (c5631 a b) := tc_col a b (p53406 a b) (p21807 a b) (p21983 a b)
theorem p53408 : (c5631 a b) = (c5581 a b) := tc_sym (p53407 a b)
theorem p53409 : (c5491 a b) = (c5574 a b) := tc_sym (p53393 a b)
theorem p53410 : (c2630 a b) = (c2667 a b) := tc_col a b (p53409 a b) (p21448 a b) (p21787 a b)
theorem p53411 : (c2667 a b) = (c2630 a b) := tc_sym (p53410 a b)
theorem p53412 : (c5491 a b) = (c5574 a b) := tc_sym (p53393 a b)
theorem p53413 : (c5491 a b) * TCGen.eval a b TCGen.A = (c616 a b) := tc_cong a b (p53412 a b) (p21786 a b) rfl
theorem p53414 : (c616 a b) * TCGen.eval a b TCGen.a = (c5491 a b) := tc_inv a b (p53413 a b)
theorem p53415 : (c5548 a b) * TCGen.eval a b TCGen.A = (c2630 a b) := tc_cong a b rfl (p21709 a b) (p53411 a b)
theorem p53416 : (c2630 a b) * TCGen.eval a b TCGen.a = (c5548 a b) := tc_inv a b (p53415 a b)
theorem p53417 : (c617 a b) = (c921 a b) := tc_sym (p53399 a b)
theorem p53418 : (c618 a b) = (c8025 a b) := tc_col a b (p53417 a b) (p1870 a b) (p39922 a b)
theorem p53419 : (c8025 a b) = (c618 a b) := tc_sym (p53418 a b)
theorem p53420 : (c617 a b) = (c921 a b) := tc_sym (p53399 a b)
theorem p53421 : (c5556 a b) = (c920 a b) := tc_col a b (p53420 a b) (p21734 a b) (p2754 a b)
theorem p53422 : (c920 a b) = (c5556 a b) := tc_sym (p53421 a b)
theorem p53423 : (c5556 a b) = (c920 a b) := tc_sym (p53422 a b)
theorem p53424 : (c5581 a b) = (c5631 a b) := tc_sym (p53408 a b)
theorem p53425 : (c9322 a b) = (c3090 a b) := tc_col a b (p53424 a b) (p50896 a b) (p21981 a b)
theorem p53426 : (c3090 a b) = (c9322 a b) := tc_sym (p53425 a b)
theorem p53427 : (c9322 a b) = (c3090 a b) := tc_sym (p53426 a b)
theorem p53428 : (c5548 a b) * TCGen.eval a b TCGen.A = (c2630 a b) := tc_inv a b (p53416 a b)
theorem p53429 : (c2630 a b) = (c2667 a b) := tc_sym (p53411 a b)
theorem p53430 : (c2619 a b) = (c2668 a b) := tc_col a b (p53429 a b) (p9862 a b) (p8859 a b)
theorem p53431 : (c2668 a b) = (c2619 a b) := tc_sym (p53430 a b)
theorem p53432 : (c2630 a b) = (c2667 a b) := tc_sym (p53411 a b)
theorem p53433 : (c2621 a b) = (c2666 a b) := tc_col a b (p53432 a b) (p8952 a b) (p8858 a b)
theorem p53434 : (c2666 a b) = (c2621 a b) := tc_sym (p53433 a b)
theorem p53435 : (c618 a b) = (c8025 a b) := tc_sym (p53419 a b)
theorem p53436 : (c3484 a b) = (c8026 a b) := tc_col a b (p53435 a b) (p11231 a b) (p39924 a b)
theorem p53437 : (c8026 a b) = (c3484 a b) := tc_sym (p53436 a b)
theorem p53438 : (c920 a b) = (c5556 a b) := tc_sym (p53423 a b)
theorem p53439 : (c920 a b) * TCGen.eval a b TCGen.a = (c617 a b) := tc_cong a b (p53438 a b) (p21733 a b) rfl
theorem p53440 : (c617 a b) * TCGen.eval a b TCGen.A = (c920 a b) := tc_inv a b (p53439 a b)
theorem p53441 : (c920 a b) = (c5556 a b) := tc_sym (p53423 a b)
theorem p53442 : (c961 a b) = (c5555 a b) := tc_col a b (p53441 a b) (p2889 a b) (p21732 a b)
theorem p53443 : (c5555 a b) = (c961 a b) := tc_sym (p53442 a b)
theorem p53444 : (c3090 a b) = (c9322 a b) := tc_sym (p53427 a b)
theorem p53445 : (c3090 a b) * TCGen.eval a b TCGen.a = (c5581 a b) := tc_cong a b (p53444 a b) (p50897 a b) rfl
theorem p53446 : (c5581 a b) * TCGen.eval a b TCGen.A = (c3090 a b) := tc_inv a b (p53445 a b)
theorem p53447 : (c2619 a b) = (c2668 a b) := tc_sym (p53431 a b)
theorem p53448 : (c5599 a b) = (c2669 a b) := tc_col a b (p53447 a b) (p21894 a b) (p8861 a b)
theorem p53449 : (c2669 a b) = (c5599 a b) := tc_sym (p53448 a b)
theorem p53450 : (c5599 a b) = (c2669 a b) := tc_sym (p53449 a b)
theorem p53451 : (c2619 a b) = (c2668 a b) := tc_sym (p53431 a b)
theorem p53452 : (c2618 a b) = (c5580 a b) := tc_col a b (p53451 a b) (p8628 a b) (p21806 a b)
theorem p53453 : (c5580 a b) = (c2618 a b) := tc_sym (p53452 a b)
theorem p53457 : (c2621 a b) = (c2666 a b) := tc_sym (p53434 a b)
theorem p53458 : (c2622 a b) = (c5532 a b) := tc_col a b (p53457 a b) (p8633 a b) (p21666 a b)
theorem p53459 : (c5532 a b) = (c2622 a b) := tc_sym (p53458 a b)
theorem p53460 : (c2621 a b) = (c2666 a b) := tc_sym (p53434 a b)
theorem p53461 : (c5494 a b) = (c2665 a b) := tc_col a b (p53460 a b) (p21520 a b) (p8856 a b)
theorem p53462 : (c2665 a b) = (c5494 a b) := tc_sym (p53461 a b)
theorem p53463 : (c5494 a b) = (c2665 a b) := tc_sym (p53462 a b)
theorem p53464 : (c3484 a b) = (c8026 a b) := tc_sym (p53437 a b)
theorem p53465 : (c5572 a b) = (c8027 a b) := tc_col a b (p53464 a b) (p21777 a b) (p39926 a b)
theorem p53466 : (c8027 a b) = (c5572 a b) := tc_sym (p53465 a b)
theorem p53467 : (c961 a b) = (c5555 a b) := tc_sym (p53443 a b)
theorem p53468 : (c5498 a b) = (c5554 a b) := tc_col a b (p53467 a b) (p21529 a b) (p21730 a b)
theorem p53469 : (c5554 a b) = (c5498 a b) := tc_sym (p53468 a b)
theorem p53470 : (c2669 a b) = (c5599 a b) := tc_sym (p53450 a b)
theorem p53471 : (c2669 a b) * TCGen.eval a b TCGen.A = (c2619 a b) := tc_cong a b (p53470 a b) (p21895 a b) rfl
theorem p53472 : (c2619 a b) * TCGen.eval a b TCGen.a = (c2669 a b) := tc_inv a b (p53471 a b)
theorem p53473 : (c2669 a b) = (c5599 a b) := tc_sym (p53450 a b)
theorem p53474 : (c3064 a b) = (c5600 a b) := tc_col a b (p53473 a b) (p10033 a b) (p21896 a b)
theorem p53475 : (c5600 a b) = (c3064 a b) := tc_sym (p53474 a b)
theorem p53476 : (c2618 a b) = (c5580 a b) := tc_sym (p53453 a b)
theorem p53477 : (c3005 a b) = (c5579 a b) := tc_col a b (p53476 a b) (p9876 a b) (p21804 a b)
theorem p53478 : (c5579 a b) = (c3005 a b) := tc_sym (p53477 a b)
theorem p53479 : (c2622 a b) = (c5532 a b) := tc_sym (p53459 a b)
theorem p53480 : (c2761 a b) = (c5533 a b) := tc_col a b (p53479 a b) (p9134 a b) (p21668 a b)
theorem p53481 : (c5533 a b) = (c2761 a b) := tc_sym (p53480 a b)
theorem p53482 : (c2665 a b) = (c5494 a b) := tc_sym (p53463 a b)
theorem p53483 : (c2665 a b) * TCGen.eval a b TCGen.a = (c2621 a b) := tc_cong a b (p53482 a b) (p21519 a b) rfl
theorem p53484 : (c2621 a b) * TCGen.eval a b TCGen.A = (c2665 a b) := tc_inv a b (p53483 a b)
theorem p53485 : (c2665 a b) = (c5494 a b) := tc_sym (p53463 a b)
theorem p53486 : (c2692 a b) = (c5493 a b) := tc_col a b (p53485 a b) (p8953 a b) (p21518 a b)
theorem p53487 : (c5493 a b) = (c2692 a b) := tc_sym (p53486 a b)
theorem p53488 : (c5572 a b) = (c8027 a b) := tc_sym (p53466 a b)
theorem p53489 : (c5572 a b) * TCGen.eval a b TCGen.a = (c2732 a b) := tc_cong a b (p53488 a b) (p39928 a b) rfl
theorem p53490 : (c2732 a b) * TCGen.eval a b TCGen.A = (c5572 a b) := tc_inv a b (p53489 a b)
theorem p53491 : (c5498 a b) = (c5554 a b) := tc_sym (p53469 a b)
theorem p53492 : (c5498 a b) * TCGen.eval a b TCGen.A = (c5507 a b) := tc_cong a b (p53491 a b) (p29128 a b) rfl
theorem p53493 : (c5507 a b) * TCGen.eval a b TCGen.a = (c5498 a b) := tc_inv a b (p53492 a b)
theorem p53494 : (c5498 a b) = (c5554 a b) := tc_sym (p53469 a b)
theorem p53495 : (c5498 a b) * TCGen.eval a b TCGen.b = (c7012 a b) := tc_cong a b (p53494 a b) (p32627 a b) rfl
theorem p53496 : (c7012 a b) * TCGen.eval a b TCGen.B = (c5498 a b) := tc_inv a b (p53495 a b)
theorem p53497 : (c3064 a b) = (c5600 a b) := tc_sym (p53475 a b)
theorem p53498 : (c5595 a b) = (c5601 a b) := tc_col a b (p53497 a b) (p21853 a b) (p21898 a b)
theorem p53499 : (c5601 a b) = (c5595 a b) := tc_sym (p53498 a b)
theorem p53500 : (c3005 a b) = (c5579 a b) := tc_sym (p53478 a b)
theorem p53501 : (c5098 a b) = (c5578 a b) := tc_col a b (p53500 a b) (p17373 a b) (p21802 a b)
theorem p53502 : (c5578 a b) = (c5098 a b) := tc_sym (p53501 a b)
theorem p53503 : (c2761 a b) = (c5533 a b) := tc_sym (p53481 a b)
theorem p53504 : (c5523 a b) = (c5534 a b) := tc_col a b (p53503 a b) (p21591 a b) (p21670 a b)
theorem p53505 : (c5534 a b) = (c5523 a b) := tc_sym (p53504 a b)
theorem p53506 : (c2692 a b) = (c5493 a b) := tc_sym (p53487 a b)
theorem p53507 : (c5557 a b) = (c5492 a b) := tc_col a b (p53506 a b) (p21735 a b) (p21516 a b)
theorem p53508 : (c5492 a b) = (c5557 a b) := tc_sym (p53507 a b)
theorem p53509 : (c5557 a b) = (c5492 a b) := tc_sym (p53508 a b)
theorem p53510 : (c5595 a b) = (c5601 a b) := tc_sym (p53499 a b)
theorem p53511 : (c5595 a b) * TCGen.eval a b TCGen.a = (c712 a b) := tc_cong a b (p53510 a b) (p21900 a b) rfl
theorem p53512 : (c712 a b) * TCGen.eval a b TCGen.A = (c5595 a b) := tc_inv a b (p53511 a b)
theorem p53513 : (c5595 a b) = (c5601 a b) := tc_sym (p53499 a b)
theorem p53514 : (c5595 a b) * TCGen.eval a b TCGen.b = (c7482 a b) := tc_cong a b (p53513 a b) (p48023 a b) rfl
theorem p53515 : (c7482 a b) * TCGen.eval a b TCGen.B = (c5595 a b) := tc_inv a b (p53514 a b)
theorem p53516 : (c5595 a b) = (c5601 a b) := tc_sym (p53499 a b)
theorem p53517 : (c5595 a b) * TCGen.eval a b TCGen.B = (c7480 a b) := tc_cong a b (p53516 a b) (p48026 a b) rfl
theorem p53518 : (c7480 a b) * TCGen.eval a b TCGen.b = (c5595 a b) := tc_inv a b (p53517 a b)
theorem p53519 : (c5098 a b) = (c5578 a b) := tc_sym (p53502 a b)
theorem p53520 : (c5098 a b) * TCGen.eval a b TCGen.A = (c5577 a b) := tc_cong a b (p53519 a b) (p21800 a b) rfl
theorem p53521 : (c5577 a b) * TCGen.eval a b TCGen.a = (c5098 a b) := tc_inv a b (p53520 a b)
theorem p53522 : (c5098 a b) = (c5578 a b) := tc_sym (p53502 a b)
theorem p53523 : (c5098 a b) * TCGen.eval a b TCGen.b = (c8200 a b) := tc_cong a b (p53522 a b) (p47170 a b) rfl
theorem p53524 : (c8200 a b) * TCGen.eval a b TCGen.B = (c5098 a b) := tc_inv a b (p53523 a b)
theorem p53525 : (c5098 a b) = (c5578 a b) := tc_sym (p53502 a b)
theorem p53526 : (c5097 a b) = (c8198 a b) := tc_col a b (p53525 a b) (p17371 a b) (p47173 a b)
theorem p53527 : (c8198 a b) = (c5097 a b) := tc_sym (p53526 a b)
theorem p53528 : (c5523 a b) = (c5534 a b) := tc_sym (p53505 a b)
theorem p53529 : (c5523 a b) * TCGen.eval a b TCGen.a = (c4869 a b) := tc_cong a b (p53528 a b) (p51078 a b) rfl
theorem p53530 : (c4869 a b) * TCGen.eval a b TCGen.A = (c5523 a b) := tc_inv a b (p53529 a b)
theorem p53531 : (c5523 a b) = (c5534 a b) := tc_sym (p53505 a b)
theorem p53532 : (c5523 a b) * TCGen.eval a b TCGen.B = (c7531 a b) := tc_cong a b (p53531 a b) (p51552 a b) rfl
theorem p53533 : (c7531 a b) * TCGen.eval a b TCGen.b = (c5523 a b) := tc_inv a b (p53532 a b)
theorem p53534 : (c5492 a b) = (c5557 a b) := tc_sym (p53509 a b)
theorem p53535 : (c5492 a b) * TCGen.eval a b TCGen.a = (c2692 a b) := tc_cong a b (p53534 a b) (p21736 a b) rfl
theorem p53536 : (c2692 a b) * TCGen.eval a b TCGen.A = (c5492 a b) := tc_inv a b (p53535 a b)
theorem p53537 : (c5097 a b) = (c8198 a b) := tc_sym (p53527 a b)
theorem p53538 : (c5097 a b) * TCGen.eval a b TCGen.A = (c8197 a b) := tc_cong a b (p53537 a b) (p41937 a b) rfl
theorem p53539 : (c8197 a b) * TCGen.eval a b TCGen.a = (c5097 a b) := tc_inv a b (p53538 a b)
theorem p53540 : (c5097 a b) = (c8198 a b) := tc_sym (p53527 a b)
theorem p53541 : (c5097 a b) * TCGen.eval a b TCGen.B = (c8203 a b) := tc_cong a b (p53540 a b) (p41958 a b) rfl
theorem p53542 : (c8203 a b) * TCGen.eval a b TCGen.b = (c5097 a b) := tc_inv a b (p53541 a b)
theorem p53543 : (c4762 a b) * TCGen.eval a b TCGen.a = (c1687 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c591 a b)) (p1753 a b)) (p1755 a b)) (p16316 a b)) (p16314 a b)) (p16313 a b)) (p16349 a b)) (p16351 a b)) (p16353 a b)) (p16354 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c591 a b)) (p1753 a b)) (p1878 a b)) (p1880 a b)) (p13764 a b)) (p13765 a b)) (p5221 a b)) rfl
theorem p53544 : (c4762 a b) = (c9083 a b) := tc_col_i a b (p53543 a b) (p48813 a b) rfl
theorem p53545 : (c9083 a b) = (c4762 a b) := tc_sym (p53544 a b)
theorem p53546 : (c4762 a b) = (c9083 a b) := tc_sym (p53545 a b)
theorem p53547 : (c4762 a b) * TCGen.eval a b TCGen.a = (c1687 a b) := tc_cong a b (p53546 a b) (p48812 a b) rfl
theorem p53549 : (c4762 a b) = (c9083 a b) := tc_sym (p53545 a b)
theorem p53550 : (c4762 a b) * TCGen.eval a b TCGen.b = (c9082 a b) := tc_cong a b (p53549 a b) (p48811 a b) rfl
theorem p53552 : (c8119 a b) * TCGen.eval a b TCGen.A = (c9582 a b) := rfl
theorem p53553 : (c9582 a b) * TCGen.eval a b TCGen.a = (c8119 a b) := tc_inv a b (p53552 a b)
theorem p53554 : (c9582 a b) * TCGen.eval a b TCGen.b = (c9583 a b) := rfl
theorem p53556 : (c9583 a b) * TCGen.eval a b TCGen.a = (c9584 a b) := rfl
theorem p53558 : (c9584 a b) * TCGen.eval a b TCGen.b = (c1299 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c591 a b)) (p1753 a b)) (p2147 a b)) (p21322 a b)) (p26973 a b)) (p26991 a b)) (p41232 a b)) (p53552 a b)) (p53554 a b)) (p53556 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c591 a b)) (p1996 a b)) (p1862 a b)) (p2011 a b)) (p28360 a b)) (p3885 a b)) (p3887 a b)) rfl
theorem p53559 : (c1299 a b) * TCGen.eval a b TCGen.B = (c9584 a b) := tc_inv a b (p53558 a b)
theorem p53560 : (c5582 a b) * TCGen.eval a b TCGen.b = (c594 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p1755 a b)) (p16316 a b)) (p16314 a b)) (p16313 a b)) (p21819 a b)) (p21997 a b)) (p21996 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p1755 a b)) (p1757 a b)) (p13755 a b)) (p13754 a b)) rfl
theorem p53561 : (c5582 a b) = (c5585 a b) := tc_col_i a b (p53560 a b) (p21827 a b) rfl
theorem p53562 : (c5585 a b) = (c5582 a b) := tc_sym (p53561 a b)
theorem p53563 : (c5582 a b) = (c5585 a b) := tc_sym (p53562 a b)
theorem p53564 : (c5583 a b) = (c5586 a b) := tc_col a b (p53563 a b) (p21821 a b) (p21829 a b)
theorem p53565 : (c5586 a b) = (c5583 a b) := tc_sym (p53564 a b)
theorem p53566 : (c5582 a b) = (c5585 a b) := tc_sym (p53562 a b)
theorem p53567 : (c5635 a b) = (c5634 a b) := tc_col a b (p53566 a b) (p21997 a b) (p21991 a b)
theorem p53568 : (c5634 a b) = (c5635 a b) := tc_sym (p53567 a b)
theorem p53569 : (c5635 a b) = (c5634 a b) := tc_sym (p53568 a b)
theorem p53570 : (c5582 a b) = (c5585 a b) := tc_sym (p53562 a b)
theorem p53571 : (c5582 a b) * TCGen.eval a b TCGen.b = (c594 a b) := tc_cong a b (p53570 a b) (p21828 a b) rfl
theorem p53572 : (c594 a b) * TCGen.eval a b TCGen.B = (c5582 a b) := tc_inv a b (p53571 a b)
theorem p53573 : (c5582 a b) = (c5585 a b) := tc_sym (p53562 a b)
theorem p53574 : (c4746 a b) = (c6213 a b) := tc_col a b (p53573 a b) (p21820 a b) (p24669 a b)
theorem p53575 : (c6213 a b) = (c4746 a b) := tc_sym (p53574 a b)
theorem p53576 : (c5583 a b) = (c5586 a b) := tc_sym (p53565 a b)
theorem p53577 : (c5584 a b) = (c5587 a b) := tc_col a b (p53576 a b) (p21823 a b) (p21831 a b)
theorem p53578 : (c5587 a b) = (c5584 a b) := tc_sym (p53577 a b)
theorem p53579 : (c5583 a b) = (c5586 a b) := tc_sym (p53565 a b)
theorem p53580 : (c5583 a b) * TCGen.eval a b TCGen.B = (c6370 a b) := tc_cong a b (p53579 a b) (p25354 a b) rfl
theorem p53581 : (c6370 a b) * TCGen.eval a b TCGen.b = (c5583 a b) := tc_inv a b (p53580 a b)
theorem p53582 : (c5634 a b) = (c5635 a b) := tc_sym (p53569 a b)
theorem p53583 : (c5634 a b) * TCGen.eval a b TCGen.a = (c5582 a b) := tc_cong a b (p53582 a b) (p21996 a b) rfl
theorem p53584 : (c5582 a b) * TCGen.eval a b TCGen.A = (c5634 a b) := tc_inv a b (p53583 a b)
theorem p53585 : (c5634 a b) * TCGen.eval a b TCGen.A = (c5584 a b) := tc_cong a b rfl (p21989 a b) (p53578 a b)
theorem p53586 : (c5584 a b) * TCGen.eval a b TCGen.a = (c5634 a b) := tc_inv a b (p53585 a b)
theorem p53587 : (c4746 a b) = (c6213 a b) := tc_sym (p53575 a b)
theorem p53588 : (c4761 a b) = (c6373 a b) := tc_col a b (p53587 a b) (p16349 a b) (p25362 a b)
theorem p53589 : (c6373 a b) = (c4761 a b) := tc_sym (p53588 a b)
theorem p53590 : (c4746 a b) = (c6213 a b) := tc_sym (p53575 a b)
theorem p53591 : (c4744 a b) = (c6212 a b) := tc_col a b (p53590 a b) (p16314 a b) (p24667 a b)
theorem p53592 : (c6212 a b) = (c4744 a b) := tc_sym (p53591 a b)
theorem p53593 : (c5634 a b) * TCGen.eval a b TCGen.A = (c5584 a b) := tc_inv a b (p53586 a b)
theorem p53594 : (c5584 a b) = (c5587 a b) := tc_sym (p53578 a b)
theorem p53595 : (c3224 a b) = (c6053 a b) := tc_col a b (p53594 a b) (p21825 a b) (p24239 a b)
theorem p53596 : (c6053 a b) = (c3224 a b) := tc_sym (p53595 a b)
theorem p53597 : (c5584 a b) = (c5587 a b) := tc_sym (p53578 a b)
theorem p53598 : (c5584 a b) * TCGen.eval a b TCGen.B = (c2604 a b) := tc_cong a b (p53597 a b) (p21833 a b) rfl
theorem p53599 : (c2604 a b) * TCGen.eval a b TCGen.b = (c5584 a b) := tc_inv a b (p53598 a b)
theorem p53600 : (c4761 a b) = (c6373 a b) := tc_sym (p53589 a b)
theorem p53601 : (c6366 a b) = (c6374 a b) := tc_col a b (p53600 a b) (p25344 a b) (p25364 a b)
theorem p53602 : (c6374 a b) = (c6366 a b) := tc_sym (p53601 a b)
theorem p53603 : (c4744 a b) = (c6212 a b) := tc_sym (p53592 a b)
theorem p53604 : (c4745 a b) = (c6211 a b) := tc_col a b (p53603 a b) (p16311 a b) (p24665 a b)
theorem p53605 : (c6211 a b) = (c4745 a b) := tc_sym (p53604 a b)
theorem p53606 : (c3224 a b) = (c6053 a b) := tc_sym (p53596 a b)
theorem p53607 : (c3223 a b) = (c6333 a b) := tc_col a b (p53606 a b) (p10502 a b) (p25095 a b)
theorem p53608 : (c6333 a b) = (c3223 a b) := tc_sym (p53607 a b)
theorem p53612 : (c6366 a b) = (c6374 a b) := tc_sym (p53602 a b)
theorem p53613 : (c6366 a b) * TCGen.eval a b TCGen.B = (c6375 a b) := tc_cong a b (p53612 a b) (p25366 a b) rfl
theorem p53615 : (c4745 a b) = (c6211 a b) := tc_sym (p53605 a b)
theorem p53616 : (c7676 a b) = (c6210 a b) := tc_col a b (p53615 a b) (p51265 a b) (p24663 a b)
theorem p53617 : (c6210 a b) = (c7676 a b) := tc_sym (p53616 a b)
theorem p53618 : (c7676 a b) = (c6210 a b) := tc_sym (p53617 a b)
theorem p53619 : (c3223 a b) = (c6333 a b) := tc_sym (p53608 a b)
theorem p53620 : (c6338 a b) = (c6334 a b) := tc_col a b (p53619 a b) (p25109 a b) (p25097 a b)
theorem p53621 : (c6334 a b) = (c6338 a b) := tc_sym (p53620 a b)
theorem p53622 : (c6338 a b) = (c6334 a b) := tc_sym (p53621 a b)
theorem p53626 : (c6210 a b) = (c7676 a b) := tc_sym (p53618 a b)
theorem p53627 : (c6210 a b) * TCGen.eval a b TCGen.a = (c4067 a b) := tc_cong a b (p53626 a b) (p51255 a b) rfl
theorem p53628 : (c4067 a b) * TCGen.eval a b TCGen.A = (c6210 a b) := tc_inv a b (p53627 a b)
theorem p53629 : (c6210 a b) = (c7676 a b) := tc_sym (p53618 a b)
theorem p53630 : (c6210 a b) * TCGen.eval a b TCGen.b = (c4745 a b) := tc_cong a b (p53629 a b) (p51266 a b) rfl
theorem p53631 : (c4745 a b) * TCGen.eval a b TCGen.B = (c6210 a b) := tc_inv a b (p53630 a b)
theorem p53632 : (c6334 a b) = (c6338 a b) := tc_sym (p53622 a b)
theorem p53633 : (c6334 a b) * TCGen.eval a b TCGen.A = (c3223 a b) := tc_cong a b (p53632 a b) (p25110 a b) rfl
theorem p53635 : (c6334 a b) = (c6338 a b) := tc_sym (p53622 a b)
theorem p53636 : (c6335 a b) = (c8307 a b) := tc_col a b (p53635 a b) (p25099 a b) (p42479 a b)
theorem p53637 : (c8307 a b) = (c6335 a b) := tc_sym (p53636 a b)
theorem p53638 : (c6334 a b) = (c6338 a b) := tc_sym (p53622 a b)
theorem p53639 : (c6334 a b) * TCGen.eval a b TCGen.B = (c6339 a b) := tc_cong a b (p53638 a b) (p25111 a b) rfl
theorem p53640 : (c6339 a b) * TCGen.eval a b TCGen.b = (c6334 a b) := tc_inv a b (p53639 a b)
theorem p53644 : (c6335 a b) = (c8307 a b) := tc_sym (p53637 a b)
theorem p53645 : (c6335 a b) * TCGen.eval a b TCGen.A = (c4067 a b) := tc_cong a b (p53644 a b) (p49348 a b) rfl
theorem p53646 : (c4067 a b) * TCGen.eval a b TCGen.a = (c6335 a b) := tc_inv a b (p53645 a b)
theorem p53647 : (c5583 a b) * TCGen.eval a b TCGen.b = (c9585 a b) := rfl
theorem p53648 : (c9585 a b) * TCGen.eval a b TCGen.B = (c5583 a b) := tc_inv a b (p53647 a b)
theorem p53649 : (c9585 a b) * TCGen.eval a b TCGen.b = (c9586 a b) := rfl
theorem p53650 : (c9586 a b) * TCGen.eval a b TCGen.B = (c9585 a b) := tc_inv a b (p53649 a b)
theorem p53651 : (c9586 a b) * TCGen.eval a b TCGen.a = (c6526 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p1755 a b)) (p16316 a b)) (p21819 a b)) (p21821 a b)) (p53647 a b)) (p53649 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p1878 a b)) (p21279 a b)) (p21313 a b)) (p7179 a b)) (p28857 a b)) rfl
theorem p53652 : (c6526 a b) * TCGen.eval a b TCGen.A = (c9586 a b) := tc_inv a b (p53651 a b)
theorem p53653 : (c6370 a b) * TCGen.eval a b TCGen.B = (c9586 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p1755 a b)) (p1757 a b)) (p53572 a b)) (p21821 a b)) (p53580 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p2147 a b)) (p2149 a b)) (p21313 a b)) (p23306 a b)) (p28819 a b)) (p53652 a b)) rfl
theorem p53654 : (c9586 a b) * TCGen.eval a b TCGen.b = (c6370 a b) := tc_inv a b (p53653 a b)
theorem p53655 : (c7795 a b) * TCGen.eval a b TCGen.a = (c9587 a b) := rfl
theorem p53656 : (c9587 a b) * TCGen.eval a b TCGen.A = (c7795 a b) := tc_inv a b (p53655 a b)
theorem p53657 : (c9587 a b) * TCGen.eval a b TCGen.a = (c9099 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p1755 a b)) (p13709 a b)) (p19221 a b)) (p4714 a b)) (p4716 a b)) (p25325 a b)) (p42633 a b)) (p37340 a b)) (p53655 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p1878 a b)) (p21279 a b)) (p21313 a b)) (p28838 a b)) (p8080 a b)) (p48876 a b)) rfl
theorem p53658 : (c9099 a b) * TCGen.eval a b TCGen.A = (c9587 a b) := tc_inv a b (p53657 a b)
theorem p53659 : (c9099 a b) * TCGen.eval a b TCGen.B = (c9094 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p1755 a b)) (p13709 a b)) (p2049 a b)) (p19261 a b)) (p4716 a b)) (p25325 a b)) (p4329 a b)) (p37343 a b)) (p53655 a b)) (p53657 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p2147 a b)) (p2149 a b)) (p21313 a b)) (p28838 a b)) (p48864 a b)) rfl
theorem p53660 : (c9099 a b) = (c9095 a b) := tc_col_i a b (p53659 a b) (p48866 a b) rfl
theorem p53661 : (c9095 a b) = (c9099 a b) := tc_sym (p53660 a b)
theorem p53662 : (c9099 a b) = (c9095 a b) := tc_sym (p53661 a b)
theorem p53663 : (c9095 a b) = (c9099 a b) := tc_sym (p53662 a b)
theorem p53664 : (c9095 a b) * TCGen.eval a b TCGen.A = (c9587 a b) := tc_cong a b (p53663 a b) (p53658 a b) rfl
theorem p53665 : (c9587 a b) * TCGen.eval a b TCGen.a = (c9095 a b) := tc_inv a b (p53664 a b)
theorem p53666 : (c9095 a b) = (c9099 a b) := tc_sym (p53662 a b)
theorem p53667 : (c9096 a b) = (c2459 a b) := tc_col a b (p53666 a b) (p48868 a b) (p48877 a b)
theorem p53668 : (c2459 a b) = (c9096 a b) := tc_sym (p53667 a b)
theorem p53669 : (c9096 a b) = (c2459 a b) := tc_sym (p53668 a b)
theorem p53670 : (c2459 a b) = (c9096 a b) := tc_sym (p53669 a b)
theorem p53671 : (c1184 a b) = (c9097 a b) := tc_col a b (p53670 a b) (p8084 a b) (p48870 a b)
theorem p53672 : (c9097 a b) = (c1184 a b) := tc_sym (p53671 a b)
theorem p53673 : (c2459 a b) = (c9096 a b) := tc_sym (p53669 a b)
theorem p53674 : (c2459 a b) * TCGen.eval a b TCGen.B = (c9095 a b) := tc_cong a b (p53673 a b) (p48869 a b) rfl
theorem p53675 : (c9095 a b) * TCGen.eval a b TCGen.b = (c2459 a b) := tc_inv a b (p53674 a b)
theorem p53676 : (c1184 a b) = (c9097 a b) := tc_sym (p53672 a b)
theorem p53677 : (c9100 a b) = (c5369 a b) := tc_col a b (p53676 a b) (p48879 a b) (p49630 a b)
theorem p53678 : (c5369 a b) = (c9100 a b) := tc_sym (p53677 a b)
theorem p53679 : (c9100 a b) = (c5369 a b) := tc_sym (p53678 a b)
theorem p53680 : (c5369 a b) = (c9100 a b) := tc_sym (p53679 a b)
theorem p53681 : (c5369 a b) * TCGen.eval a b TCGen.B = (c1184 a b) := tc_cong a b (p53680 a b) (p48880 a b) rfl
theorem p53682 : (c1184 a b) * TCGen.eval a b TCGen.b = (c5369 a b) := tc_inv a b (p53681 a b)
theorem p53683 : (c4744 a b) * TCGen.eval a b TCGen.B = (c9588 a b) := rfl
theorem p53684 : (c9588 a b) * TCGen.eval a b TCGen.b = (c4744 a b) := tc_inv a b (p53683 a b)
theorem p53685 : (c9588 a b) * TCGen.eval a b TCGen.a = (c9589 a b) := rfl
theorem p53687 : (c9589 a b) * TCGen.eval a b TCGen.b = (c9590 a b) := rfl
theorem p53689 : (c9590 a b) * TCGen.eval a b TCGen.A = (c9591 a b) := rfl
theorem p53691 : (c9591 a b) * TCGen.eval a b TCGen.B = (c9592 a b) := rfl
theorem p53693 : (c9592 a b) * TCGen.eval a b TCGen.a = (c9593 a b) := rfl
theorem p53695 : (c9593 a b) * TCGen.eval a b TCGen.b = (c9594 a b) := rfl
theorem p53697 : (c9594 a b) * TCGen.eval a b TCGen.A = (c9595 a b) := rfl
theorem p53699 : (c9595 a b) * TCGen.eval a b TCGen.B = (c6466 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p1755 a b)) (p16316 a b)) (p16314 a b)) (p53683 a b)) (p53685 a b)) (p53687 a b)) (p53689 a b)) (p53691 a b)) (p53693 a b)) (p53695 a b)) (p53697 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p2147 a b)) (p16408 a b)) (p29905 a b)) (p51449 a b)) rfl
theorem p53701 : (c9320 a b) * TCGen.eval a b TCGen.B = (c9596 a b) := rfl
theorem p53703 : (c9596 a b) * TCGen.eval a b TCGen.a = (c9597 a b) := rfl
theorem p53705 : (c9597 a b) * TCGen.eval a b TCGen.B = (c7171 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p1755 a b)) (p1757 a b)) (p53572 a b)) (p21820 a b)) (p16349 a b)) (p41361 a b)) (p50870 a b)) (p53701 a b)) (p53703 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c592 a b)) (p2147 a b)) (p2149 a b)) (p21278 a b)) (p1880 a b)) (p13767 a b)) (p44133 a b)) rfl
theorem p53707 : (c1687 a b) * TCGen.eval a b TCGen.B = (c9598 a b) := rfl
theorem p53708 : (c9598 a b) * TCGen.eval a b TCGen.b = (c1687 a b) := tc_inv a b (p53707 a b)
theorem p53710 : (c627 a b) * TCGen.eval a b TCGen.a = (c9599 a b) := rfl
theorem p53711 : (c9599 a b) * TCGen.eval a b TCGen.A = (c627 a b) := tc_inv a b (p53710 a b)
theorem p53712 : (c9599 a b) * TCGen.eval a b TCGen.a = (c6216 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p13709 a b)) (p1877 a b)) (p1996 a b)) (p1862 a b)) (p1864 a b)) (p2001 a b)) (p53710 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p16316 a b)) (p16314 a b)) (p16311 a b)) (p24679 a b)) rfl
theorem p53713 : (c6216 a b) * TCGen.eval a b TCGen.A = (c9599 a b) := tc_inv a b (p53712 a b)
theorem p53714 : (c4769 a b) * TCGen.eval a b TCGen.a = (c9600 a b) := rfl
theorem p53715 : (c9600 a b) * TCGen.eval a b TCGen.A = (c4769 a b) := tc_inv a b (p53714 a b)
theorem p53716 : (c9600 a b) * TCGen.eval a b TCGen.b = (c9601 a b) := rfl
theorem p53717 : (c9601 a b) * TCGen.eval a b TCGen.B = (c9600 a b) := tc_inv a b (p53716 a b)
theorem p53718 : (c9601 a b) * TCGen.eval a b TCGen.b = (c5634 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p13709 a b)) (p19221 a b)) (p4714 a b)) (p4716 a b)) (p4718 a b)) (p19328 a b)) (p53714 a b)) (p53716 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p1757 a b)) (p53572 a b)) (p53584 a b)) rfl
theorem p53719 : (c5634 a b) * TCGen.eval a b TCGen.B = (c9601 a b) := tc_inv a b (p53718 a b)
theorem p53720 : (c4774 a b) * TCGen.eval a b TCGen.a = (c9602 a b) := rfl
theorem p53721 : (c9602 a b) * TCGen.eval a b TCGen.A = (c4774 a b) := tc_inv a b (p53720 a b)
theorem p53722 : (c9602 a b) * TCGen.eval a b TCGen.B = (c4244 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p13709 a b)) (p2049 a b)) (p19261 a b)) (p4716 a b)) (p19303 a b)) (p16382 a b)) (p53720 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p16316 a b)) (p21819 a b)) (p53584 a b)) (p29750 a b)) rfl
theorem p53723 : (c4244 a b) * TCGen.eval a b TCGen.b = (c9602 a b) := tc_inv a b (p53722 a b)
theorem p53724 : (c1686 a b) * TCGen.eval a b TCGen.a = (c9603 a b) := rfl
theorem p53725 : (c9603 a b) * TCGen.eval a b TCGen.A = (c1686 a b) := tc_inv a b (p53724 a b)
theorem p53726 : (c9603 a b) * TCGen.eval a b TCGen.a = (c4370 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p13709 a b)) (p1877 a b)) (p1753 a b)) (p1878 a b)) (p1882 a b)) (p1922 a b)) (p13765 a b)) (p5221 a b)) (p5219 a b)) (p53724 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p16316 a b)) (p16314 a b)) (p16311 a b)) (p51262 a b)) (p14915 a b)) rfl
theorem p53727 : (c4370 a b) * TCGen.eval a b TCGen.A = (c9603 a b) := tc_inv a b (p53726 a b)
theorem p53728 : (c6447 a b) * TCGen.eval a b TCGen.a = (c9604 a b) := rfl
theorem p53729 : (c9604 a b) * TCGen.eval a b TCGen.A = (c6447 a b) := tc_inv a b (p53728 a b)
theorem p53730 : (c9604 a b) * TCGen.eval a b TCGen.B = (c9605 a b) := rfl
theorem p53731 : (c9605 a b) * TCGen.eval a b TCGen.b = (c9604 a b) := tc_inv a b (p53730 a b)
theorem p53732 : (c9605 a b) * TCGen.eval a b TCGen.a = (c9588 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p13709 a b)) (p19221 a b)) (p4713 a b)) (p4711 a b)) (p22137 a b)) (p783 a b)) (p35424 a b)) (p35429 a b)) (p33942 a b)) (p25896 a b)) (p53728 a b)) (p53730 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p16316 a b)) (p16314 a b)) (p53683 a b)) rfl
theorem p53733 : (c9588 a b) * TCGen.eval a b TCGen.A = (c9605 a b) := tc_inv a b (p53732 a b)
theorem p53734 : (c7096 a b) * TCGen.eval a b TCGen.b = (c9606 a b) := rfl
theorem p53735 : (c9606 a b) * TCGen.eval a b TCGen.B = (c7096 a b) := tc_inv a b (p53734 a b)
theorem p53736 : (c9606 a b) * TCGen.eval a b TCGen.A = (c9607 a b) := rfl
theorem p53737 : (c9607 a b) * TCGen.eval a b TCGen.a = (c9606 a b) := tc_inv a b (p53736 a b)
theorem p53738 : (c9607 a b) * TCGen.eval a b TCGen.b = (c9608 a b) := rfl
theorem p53739 : (c9608 a b) * TCGen.eval a b TCGen.B = (c9607 a b) := tc_inv a b (p53738 a b)
theorem p53740 : (c9608 a b) * TCGen.eval a b TCGen.a = (c9609 a b) := rfl
theorem p53741 : (c9609 a b) * TCGen.eval a b TCGen.A = (c9608 a b) := tc_inv a b (p53740 a b)
theorem p53742 : (c9609 a b) * TCGen.eval a b TCGen.b = (c6081 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p13709 a b)) (p19221 a b)) (p39607 a b)) (p14909 a b)) (p39626 a b)) (p53734 a b)) (p53736 a b)) (p53738 a b)) (p53740 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p1757 a b)) (p1759 a b)) (p6725 a b)) (p41108 a b)) (p19874 a b)) (p41073 a b)) rfl
theorem p53743 : (c6081 a b) * TCGen.eval a b TCGen.B = (c9609 a b) := tc_inv a b (p53742 a b)
theorem p53744 : (c4369 a b) * TCGen.eval a b TCGen.A = (c4746 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p13709 a b)) (p19221 a b)) (p39607 a b)) (p39616 a b)) (p15427 a b)) (p43436 a b)) (p43392 a b)) (p14438 a b)) (p14440 a b)) (p14265 a b)) (p14235 a b)) (p14511 a b)) (p14513 a b)) (p14913 a b)) (path_step a b (path_nil a b (c593 a b)) (p16316 a b)) rfl
theorem p53745 : (c4369 a b) = (c4761 a b) := tc_col_i a b (p53744 a b) (p16349 a b) rfl
theorem p53746 : (c4761 a b) = (c4369 a b) := tc_sym (p53745 a b)
theorem p53747 : (c4369 a b) = (c4761 a b) := tc_sym (p53746 a b)
theorem p53748 : (c4745 a b) = (c6366 a b) := tc_col a b (p53747 a b) (p51263 a b) (p25344 a b)
theorem p53749 : (c6366 a b) = (c4745 a b) := tc_sym (p53748 a b)
theorem p53750 : (c4369 a b) = (c4761 a b) := tc_sym (p53746 a b)
theorem p53751 : (c4369 a b) * TCGen.eval a b TCGen.A = (c4746 a b) := tc_cong a b (p53750 a b) (p16350 a b) rfl
theorem p53752 : (c4746 a b) * TCGen.eval a b TCGen.a = (c4369 a b) := tc_inv a b (p53751 a b)
theorem p53753 : (c4369 a b) = (c4761 a b) := tc_sym (p53746 a b)
theorem p53754 : (c4370 a b) = (c4762 a b) := tc_col a b (p53753 a b) (p14915 a b) (p16351 a b)
theorem p53755 : (c4762 a b) = (c4370 a b) := tc_sym (p53754 a b)
theorem p53756 : (c4369 a b) = (c4761 a b) := tc_sym (p53746 a b)
theorem p53757 : (c4241 a b) = (c8124 a b) := tc_col a b (p53756 a b) (p14914 a b) (p41361 a b)
theorem p53758 : (c8124 a b) = (c4241 a b) := tc_sym (p53757 a b)
theorem p53759 : (c4745 a b) = (c6366 a b) := tc_sym (p53749 a b)
theorem p53760 : (c6216 a b) = (c6367 a b) := tc_col a b (p53759 a b) (p24679 a b) (p25346 a b)
theorem p53761 : (c6367 a b) = (c6216 a b) := tc_sym (p53760 a b)
theorem p53762 : (c4745 a b) = (c6366 a b) := tc_sym (p53749 a b)
theorem p53763 : (c6210 a b) = (c6375 a b) := tc_col a b (p53762 a b) (p53631 a b) (p53613 a b)
theorem p53764 : (c6375 a b) = (c6210 a b) := tc_sym (p53763 a b)
theorem p53765 : (c4370 a b) = (c4762 a b) := tc_sym (p53755 a b)
theorem p53766 : (c4370 a b) * TCGen.eval a b TCGen.a = (c1687 a b) := tc_cong a b (p53765 a b) (p53547 a b) rfl
theorem p53767 : (c1687 a b) * TCGen.eval a b TCGen.A = (c4370 a b) := tc_inv a b (p53766 a b)
theorem p53768 : (c4370 a b) = (c4762 a b) := tc_sym (p53755 a b)
theorem p53769 : (c9603 a b) = (c4763 a b) := tc_col a b (p53768 a b) (p53727 a b) (p16353 a b)
theorem p53770 : (c4763 a b) = (c9603 a b) := tc_sym (p53769 a b)
theorem p53771 : (c9603 a b) = (c4763 a b) := tc_sym (p53770 a b)
theorem p53772 : (c4370 a b) = (c4762 a b) := tc_sym (p53755 a b)
theorem p53773 : (c4268 a b) = (c9082 a b) := tc_col a b (p53772 a b) (p43481 a b) (p53550 a b)
theorem p53774 : (c9082 a b) = (c4268 a b) := tc_sym (p53773 a b)
theorem p53775 : (c4241 a b) = (c8124 a b) := tc_sym (p53758 a b)
theorem p53776 : (c4242 a b) = (c4328 a b) := tc_col a b (p53775 a b) (p14515 a b) (p46309 a b)
theorem p53777 : (c4328 a b) = (c4242 a b) := tc_sym (p53776 a b)
theorem p53778 : (c4241 a b) = (c8124 a b) := tc_sym (p53758 a b)
theorem p53779 : (c4268 a b) = (c9320 a b) := tc_col a b (p53778 a b) (p14651 a b) (p50870 a b)
theorem p53780 : (c9320 a b) = (c4268 a b) := tc_sym (p53779 a b)
theorem p53781 : (c6216 a b) = (c6367 a b) := tc_sym (p53761 a b)
theorem p53782 : (c6216 a b) * TCGen.eval a b TCGen.a = (c9581 a b) := tc_cong a b (p53781 a b) (p53357 a b) rfl
theorem p53783 : (c9581 a b) * TCGen.eval a b TCGen.A = (c6216 a b) := tc_inv a b (p53782 a b)
theorem p53784 : (c6216 a b) = (c6367 a b) := tc_sym (p53761 a b)
theorem p53785 : (c6215 a b) = (c6368 a b) := tc_col a b (p53784 a b) (p24677 a b) (p25348 a b)
theorem p53786 : (c6368 a b) = (c6215 a b) := tc_sym (p53785 a b)
theorem p53787 : (c6210 a b) = (c6375 a b) := tc_sym (p53764 a b)
theorem p53788 : (c6209 a b) = (c6376 a b) := tc_col a b (p53787 a b) (p24661 a b) (p25368 a b)
theorem p53789 : (c6376 a b) = (c6209 a b) := tc_sym (p53788 a b)
theorem p53790 : (c4763 a b) = (c9603 a b) := tc_sym (p53771 a b)
theorem p53791 : (c4763 a b) * TCGen.eval a b TCGen.a = (c4370 a b) := tc_cong a b (p53790 a b) (p53726 a b) rfl
theorem p53792 : (c4370 a b) * TCGen.eval a b TCGen.A = (c4763 a b) := tc_inv a b (p53791 a b)
theorem p53793 : (c4763 a b) = (c9603 a b) := tc_sym (p53771 a b)
theorem p53794 : (c4763 a b) * TCGen.eval a b TCGen.A = (c1686 a b) := tc_cong a b (p53793 a b) (p53725 a b) rfl
theorem p53795 : (c1686 a b) * TCGen.eval a b TCGen.a = (c4763 a b) := tc_inv a b (p53794 a b)
theorem p53796 : (c4268 a b) = (c9082 a b) := tc_sym (p53774 a b)
theorem p53797 : (c4269 a b) = (c9081 a b) := tc_col a b (p53796 a b) (p14653 a b) (p48809 a b)
theorem p53798 : (c9081 a b) = (c4269 a b) := tc_sym (p53797 a b)
theorem p53799 : (c4242 a b) = (c4328 a b) := tc_sym (p53777 a b)
theorem p53800 : (c4242 a b) * TCGen.eval a b TCGen.a = (c4267 a b) := tc_cong a b (p53799 a b) (p14817 a b) rfl
theorem p53801 : (c4267 a b) * TCGen.eval a b TCGen.A = (c4242 a b) := tc_inv a b (p53800 a b)
theorem p53802 : (c4242 a b) = (c4328 a b) := tc_sym (p53777 a b)
theorem p53803 : (c4242 a b) * TCGen.eval a b TCGen.b = (c8126 a b) := tc_cong a b (p53802 a b) (p46311 a b) rfl
theorem p53804 : (c8126 a b) * TCGen.eval a b TCGen.B = (c4242 a b) := tc_inv a b (p53803 a b)
theorem p53805 : (c4268 a b) = (c9320 a b) := tc_sym (p53780 a b)
theorem p53806 : (c4269 a b) = (c9319 a b) := tc_col a b (p53805 a b) (p14653 a b) (p50868 a b)
theorem p53807 : (c9319 a b) = (c4269 a b) := tc_sym (p53806 a b)
theorem p53808 : (c4268 a b) = (c9320 a b) := tc_sym (p53780 a b)
theorem p53809 : (c4370 a b) = (c9596 a b) := tc_col a b (p53808 a b) (p43482 a b) (p53701 a b)
theorem p53810 : (c9596 a b) = (c4370 a b) := tc_sym (p53809 a b)
theorem p53811 : (c6215 a b) = (c6368 a b) := tc_sym (p53786 a b)
theorem p53812 : (c9477 a b) = (c6369 a b) := tc_col a b (p53811 a b) (p52606 a b) (p25350 a b)
theorem p53813 : (c6369 a b) = (c9477 a b) := tc_sym (p53812 a b)
theorem p53814 : (c9477 a b) = (c6369 a b) := tc_sym (p53813 a b)
theorem p53815 : (c6209 a b) = (c6376 a b) := tc_sym (p53789 a b)
theorem p53816 : (c6209 a b) * TCGen.eval a b TCGen.a = (c6377 a b) := tc_cong a b (p53815 a b) (p25370 a b) rfl
theorem p53817 : (c6377 a b) * TCGen.eval a b TCGen.A = (c6209 a b) := tc_inv a b (p53816 a b)
theorem p53818 : (c4269 a b) = (c9081 a b) := tc_sym (p53798 a b)
theorem p53819 : (c4269 a b) * TCGen.eval a b TCGen.B = (c9080 a b) := tc_cong a b (p53818 a b) (p48807 a b) rfl
theorem p53820 : (c9080 a b) * TCGen.eval a b TCGen.b = (c4269 a b) := tc_inv a b (p53819 a b)
theorem p53821 : (c4269 a b) = (c9319 a b) := tc_sym (p53807 a b)
theorem p53822 : (c4269 a b) * TCGen.eval a b TCGen.A = (c3847 a b) := tc_cong a b (p53821 a b) (p50866 a b) rfl
theorem p53823 : (c3847 a b) * TCGen.eval a b TCGen.a = (c4269 a b) := tc_inv a b (p53822 a b)
theorem p53824 : (c4269 a b) = (c9319 a b) := tc_sym (p53807 a b)
theorem p53825 : (c4269 a b) * TCGen.eval a b TCGen.b = (c9323 a b) := tc_cong a b (p53824 a b) (p50901 a b) rfl
theorem p53826 : (c9323 a b) * TCGen.eval a b TCGen.B = (c4269 a b) := tc_inv a b (p53825 a b)
theorem p53827 : (c4370 a b) = (c9596 a b) := tc_sym (p53810 a b)
theorem p53828 : (c1687 a b) = (c9597 a b) := tc_col a b (p53827 a b) (p53766 a b) (p53703 a b)
theorem p53829 : (c9597 a b) = (c1687 a b) := tc_sym (p53828 a b)
theorem p53830 : (c6369 a b) = (c9477 a b) := tc_sym (p53814 a b)
theorem p53831 : (c6369 a b) * TCGen.eval a b TCGen.A = (c6215 a b) := tc_cong a b (p53830 a b) (p52607 a b) rfl
theorem p53832 : (c6215 a b) * TCGen.eval a b TCGen.a = (c6369 a b) := tc_inv a b (p53831 a b)
theorem p53833 : (c6369 a b) = (c9477 a b) := tc_sym (p53814 a b)
theorem p53834 : (c6369 a b) * TCGen.eval a b TCGen.b = (c9478 a b) := tc_cong a b (p53833 a b) (p52608 a b) rfl
theorem p53835 : (c9478 a b) * TCGen.eval a b TCGen.B = (c6369 a b) := tc_inv a b (p53834 a b)
theorem p53836 : (c1687 a b) = (c9597 a b) := tc_sym (p53829 a b)
theorem p53837 : (c9598 a b) = (c7171 a b) := tc_col a b (p53836 a b) (p53707 a b) (p53705 a b)
theorem p53838 : (c7171 a b) = (c9598 a b) := tc_sym (p53837 a b)
theorem p53839 : (c9598 a b) = (c7171 a b) := tc_sym (p53838 a b)
theorem p53840 : (c7171 a b) = (c9598 a b) := tc_sym (p53839 a b)
theorem p53841 : (c7171 a b) * TCGen.eval a b TCGen.b = (c1687 a b) := tc_cong a b (p53840 a b) (p53708 a b) rfl
theorem p53842 : (c1687 a b) * TCGen.eval a b TCGen.B = (c7171 a b) := tc_inv a b (p53841 a b)
theorem p53843 : (c6709 a b) * TCGen.eval a b TCGen.b = (c4744 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p13709 a b)) (p19221 a b)) (p4714 a b)) (p19260 a b)) (p2312 a b)) (p12954 a b)) (p16293 a b)) (p16918 a b)) (p16234 a b)) (p17044 a b)) (p28718 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c593 a b)) (p1757 a b)) (p53572 a b)) (p21820 a b)) (p16314 a b)) rfl
theorem p53844 : (c6709 a b) = (c9588 a b) := tc_col_i a b (p53843 a b) (p53683 a b) rfl
theorem p53845 : (c9588 a b) = (c6709 a b) := tc_sym (p53844 a b)
theorem p53846 : (c6709 a b) = (c9588 a b) := tc_sym (p53845 a b)
theorem p53847 : (c6709 a b) * TCGen.eval a b TCGen.a = (c9589 a b) := tc_cong a b (p53846 a b) (p53685 a b) rfl
theorem p53848 : (c9589 a b) * TCGen.eval a b TCGen.A = (c6709 a b) := tc_inv a b (p53847 a b)
theorem p53849 : (c6709 a b) = (c9588 a b) := tc_sym (p53845 a b)
theorem p53850 : (c6708 a b) = (c9605 a b) := tc_col a b (p53849 a b) (p26846 a b) (p53733 a b)
theorem p53851 : (c9605 a b) = (c6708 a b) := tc_sym (p53850 a b)
theorem p53852 : (c6709 a b) = (c9588 a b) := tc_sym (p53845 a b)
theorem p53853 : (c6709 a b) * TCGen.eval a b TCGen.b = (c4744 a b) := tc_cong a b (p53852 a b) (p53684 a b) rfl
theorem p53854 : (c4744 a b) * TCGen.eval a b TCGen.B = (c6709 a b) := tc_inv a b (p53853 a b)
theorem p53855 : (c6708 a b) = (c9605 a b) := tc_sym (p53851 a b)
theorem p53856 : (c6708 a b) * TCGen.eval a b TCGen.b = (c9604 a b) := tc_cong a b (p53855 a b) (p53731 a b) rfl
theorem p53857 : (c9604 a b) * TCGen.eval a b TCGen.B = (c6708 a b) := tc_inv a b (p53856 a b)
theorem p53858 : (c2131 a b) * TCGen.eval a b TCGen.a = (c9601 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c594 a b)) (p1759 a b)) (p13777 a b)) (p6456 a b)) (p13794 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c594 a b)) (p53572 a b)) (p53584 a b)) (p53719 a b)) rfl
theorem p53859 : (c9601 a b) * TCGen.eval a b TCGen.A = (c2131 a b) := tc_inv a b (p53858 a b)
theorem p53860 : (c6382 a b) * TCGen.eval a b TCGen.a = (c6371 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c594 a b)) (p1759 a b)) (p1761 a b)) (p6269 a b)) (p6334 a b)) (p6338 a b)) (p2802 a b)) (p13798 a b)) (p25361 a b)) (p25384 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c594 a b)) (p53572 a b)) (p53584 a b)) (p53593 a b)) (p21824 a b)) (p53580 a b)) (p25356 a b)) rfl
theorem p53861 : (c6371 a b) * TCGen.eval a b TCGen.A = (c6382 a b) := tc_inv a b (p53860 a b)
theorem p53862 : (c7803 a b) * TCGen.eval a b TCGen.a = (c9610 a b) := rfl
theorem p53863 : (c9610 a b) * TCGen.eval a b TCGen.A = (c7803 a b) := tc_inv a b (p53862 a b)
theorem p53864 : (c9610 a b) * TCGen.eval a b TCGen.b = (c9611 a b) := rfl
theorem p53865 : (c9611 a b) * TCGen.eval a b TCGen.B = (c9610 a b) := tc_inv a b (p53864 a b)
theorem p53866 : (c9611 a b) * TCGen.eval a b TCGen.a = (c9612 a b) := rfl
theorem p53867 : (c9612 a b) * TCGen.eval a b TCGen.A = (c9611 a b) := tc_inv a b (p53866 a b)
theorem p53868 : (c9612 a b) * TCGen.eval a b TCGen.B = (c5410 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c594 a b)) (p1759 a b)) (p13777 a b)) (p6456 a b)) (p37364 a b)) (p53862 a b)) (p53864 a b)) (p53866 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c594 a b)) (p1758 a b)) (p1756 a b)) (p1878 a b)) (p1880 a b)) (p13767 a b)) (p20772 a b)) (p20984 a b)) (p20986 a b)) rfl
theorem p53869 : (c5410 a b) * TCGen.eval a b TCGen.b = (c9612 a b) := tc_inv a b (p53868 a b)
theorem p53870 : (c1678 a b) * TCGen.eval a b TCGen.A = (c9613 a b) := rfl
theorem p53871 : (c9613 a b) * TCGen.eval a b TCGen.a = (c1678 a b) := tc_inv a b (p53870 a b)
theorem p53872 : (c9613 a b) * TCGen.eval a b TCGen.b = (c6371 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c594 a b)) (p1759 a b)) (p13777 a b)) (p20169 a b)) (p20174 a b)) (p6250 a b)) (p31143 a b)) (p16706 a b)) (p5253 a b)) (p5196 a b)) (p5198 a b)) (p53870 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c594 a b)) (p53572 a b)) (p21821 a b)) (p53580 a b)) (p25356 a b)) rfl
theorem p53873 : (c6371 a b) * TCGen.eval a b TCGen.B = (c9613 a b) := tc_inv a b (p53872 a b)
theorem p53874 : (c9600 a b) * TCGen.eval a b TCGen.B = (c4244 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c594 a b)) (p1759 a b)) (p6725 a b)) (p23149 a b)) (p22927 a b)) (p6456 a b)) (p37364 a b)) (p52929 a b)) (p47580 a b)) (p53858 a b)) (p53717 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c594 a b)) (p1758 a b)) (p16316 a b)) (p21819 a b)) (p53584 a b)) (p29750 a b)) rfl
theorem p53875 : (c9600 a b) = (c9602 a b) := tc_col_i a b (p53874 a b) (p53723 a b) rfl
theorem p53876 : (c9602 a b) = (c9600 a b) := tc_sym (p53875 a b)
theorem p53877 : (c9600 a b) = (c9602 a b) := tc_sym (p53876 a b)
theorem p53878 : (c4769 a b) = (c4774 a b) := tc_col a b (p53877 a b) (p53715 a b) (p53721 a b)
theorem p53879 : (c4774 a b) = (c4769 a b) := tc_sym (p53878 a b)
theorem p53880 : (c9600 a b) = (c9602 a b) := tc_sym (p53876 a b)
theorem p53881 : (c9600 a b) * TCGen.eval a b TCGen.B = (c4244 a b) := tc_cong a b (p53880 a b) (p53722 a b) rfl
theorem p53882 : (c4244 a b) * TCGen.eval a b TCGen.b = (c9600 a b) := tc_inv a b (p53881 a b)
theorem p53883 : (c4769 a b) = (c4774 a b) := tc_sym (p53879 a b)
theorem p53884 : (c4770 a b) = (c4716 a b) := tc_col a b (p53883 a b) (p16371 a b) (p16383 a b)
theorem p53885 : (c4716 a b) = (c4770 a b) := tc_sym (p53884 a b)
theorem p53886 : (c4770 a b) = (c4716 a b) := tc_sym (p53885 a b)
theorem p53887 : (c4716 a b) = (c4770 a b) := tc_sym (p53886 a b)
theorem p53888 : (c4667 a b) = (c4771 a b) := tc_col a b (p53887 a b) (p16232 a b) (p16373 a b)
theorem p53889 : (c4771 a b) = (c4667 a b) := tc_sym (p53888 a b)
theorem p53890 : (c4716 a b) = (c4770 a b) := tc_sym (p53886 a b)
theorem p53891 : (c4716 a b) * TCGen.eval a b TCGen.B = (c4769 a b) := tc_cong a b (p53890 a b) (p16372 a b) rfl
theorem p53892 : (c4769 a b) * TCGen.eval a b TCGen.b = (c4716 a b) := tc_inv a b (p53891 a b)
theorem p53893 : (c4667 a b) = (c4771 a b) := tc_sym (p53889 a b)
theorem p53894 : (c4666 a b) = (c4662 a b) := tc_col a b (p53893 a b) (p16110 a b) (p16375 a b)
theorem p53895 : (c4662 a b) = (c4666 a b) := tc_sym (p53894 a b)
theorem p53896 : (c4666 a b) = (c4662 a b) := tc_sym (p53895 a b)
theorem p53897 : (c4662 a b) = (c4666 a b) := tc_sym (p53896 a b)
theorem p53898 : (c4662 a b) * TCGen.eval a b TCGen.a = (c5743 a b) := tc_cong a b (p53897 a b) (p23068 a b) rfl
theorem p53899 : (c5743 a b) * TCGen.eval a b TCGen.A = (c4662 a b) := tc_inv a b (p53898 a b)
theorem p53900 : (c4662 a b) = (c4666 a b) := tc_sym (p53896 a b)
theorem p53901 : (c4661 a b) = (c4665 a b) := tc_col a b (p53900 a b) (p16098 a b) (p16108 a b)
theorem p53902 : (c4665 a b) = (c4661 a b) := tc_sym (p53901 a b)
theorem p53903 : (c4662 a b) = (c4666 a b) := tc_sym (p53896 a b)
theorem p53904 : (c4662 a b) * TCGen.eval a b TCGen.B = (c4667 a b) := tc_cong a b (p53903 a b) (p16109 a b) rfl
theorem p53905 : (c4667 a b) * TCGen.eval a b TCGen.b = (c4662 a b) := tc_inv a b (p53904 a b)
theorem p53906 : (c4661 a b) = (c4665 a b) := tc_sym (p53902 a b)
theorem p53907 : (c4661 a b) * TCGen.eval a b TCGen.A = (c5742 a b) := tc_cong a b (p53906 a b) (p23057 a b) rfl
theorem p53908 : (c5742 a b) * TCGen.eval a b TCGen.a = (c4661 a b) := tc_inv a b (p53907 a b)
theorem p53909 : (c4661 a b) = (c4665 a b) := tc_sym (p53902 a b)
theorem p53910 : (c4661 a b) * TCGen.eval a b TCGen.b = (c4664 a b) := tc_cong a b (p53909 a b) (p16106 a b) rfl
theorem p53911 : (c4664 a b) * TCGen.eval a b TCGen.B = (c4661 a b) := tc_inv a b (p53910 a b)
theorem p53912 : (c9601 a b) * TCGen.eval a b TCGen.a = (c9614 a b) := rfl
theorem p53913 : (c9614 a b) * TCGen.eval a b TCGen.A = (c9601 a b) := tc_inv a b (p53912 a b)
theorem p53915 : (c9331 a b) * TCGen.eval a b TCGen.a = (c6753 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c595 a b)) (p1761 a b)) (p6269 a b)) (p6334 a b)) (p6338 a b)) (p2802 a b)) (p50994 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c595 a b)) (p6725 a b)) (p41108 a b)) (p10456 a b)) (p28926 a b)) (p27253 a b)) rfl
theorem p53916 : (c6753 a b) * TCGen.eval a b TCGen.A = (c9331 a b) := tc_inv a b (p53915 a b)
theorem p53917 : (c6102 a b) * TCGen.eval a b TCGen.B = (c9615 a b) := rfl
theorem p53918 : (c9615 a b) * TCGen.eval a b TCGen.b = (c6102 a b) := tc_inv a b (p53917 a b)
theorem p53919 : (c9615 a b) * TCGen.eval a b TCGen.a = (c4950 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c595 a b)) (p1761 a b)) (p6269 a b)) (p6689 a b)) (p6691 a b)) (p24367 a b)) (p53917 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c595 a b)) (p13777 a b)) (p20169 a b)) (p6461 a b)) (p23079 a b)) (p31130 a b)) rfl
theorem p53920 : (c4950 a b) * TCGen.eval a b TCGen.A = (c9615 a b) := tc_inv a b (p53919 a b)
theorem p53921 : (c9614 a b) * TCGen.eval a b TCGen.a = (c2132 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c595 a b)) (p1761 a b)) (p6269 a b)) (p13754 a b)) (p53572 a b)) (p21821 a b)) (p21823 a b)) (p53586 a b)) (p53719 a b)) (p53912 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c595 a b)) (p13777 a b)) (p20169 a b)) (p6461 a b)) (p6459 a b)) (p13794 a b)) (p6713 a b)) rfl
theorem p53922 : (c9614 a b) = (c4987 a b) := tc_col_i a b (p53921 a b) (p47564 a b) rfl
theorem p53923 : (c4987 a b) = (c9614 a b) := tc_sym (p53922 a b)
theorem p53924 : (c9614 a b) = (c4987 a b) := tc_sym (p53923 a b)
theorem p53925 : (c4987 a b) = (c9614 a b) := tc_sym (p53924 a b)
theorem p53926 : (c4987 a b) * TCGen.eval a b TCGen.A = (c9601 a b) := tc_cong a b (p53925 a b) (p53913 a b) rfl
theorem p53927 : (c9601 a b) * TCGen.eval a b TCGen.a = (c4987 a b) := tc_inv a b (p53926 a b)
theorem p53928 : (c9303 a b) * TCGen.eval a b TCGen.a = (c9616 a b) := rfl
theorem p53929 : (c9616 a b) * TCGen.eval a b TCGen.A = (c9303 a b) := tc_inv a b (p53928 a b)
theorem p53930 : (c9616 a b) * TCGen.eval a b TCGen.b = (c9617 a b) := rfl
theorem p53932 : (c9617 a b) * TCGen.eval a b TCGen.b = (c9618 a b) := rfl
theorem p53933 : (c9618 a b) * TCGen.eval a b TCGen.B = (c9617 a b) := tc_inv a b (p53932 a b)
theorem p53934 : (c9618 a b) * TCGen.eval a b TCGen.a = (c6200 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c595 a b)) (p1761 a b)) (p6269 a b)) (p6334 a b)) (p8041 a b)) (p25161 a b)) (p50875 a b)) (p14876 a b)) (p50778 a b)) (p50739 a b)) (p53928 a b)) (p53930 a b)) (p53932 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c595 a b)) (p6725 a b)) (p23149 a b)) (p24635 a b)) rfl
theorem p53935 : (c6200 a b) * TCGen.eval a b TCGen.A = (c9618 a b) := tc_inv a b (p53934 a b)
theorem p53936 : (c9616 a b) * TCGen.eval a b TCGen.B = (c9619 a b) := rfl
theorem p53937 : (c9619 a b) * TCGen.eval a b TCGen.b = (c9616 a b) := tc_inv a b (p53936 a b)
theorem p53938 : (c9619 a b) * TCGen.eval a b TCGen.B = (c9618 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c595 a b)) (p1761 a b)) (p6269 a b)) (p6689 a b)) (p6757 a b)) (p25161 a b)) (p50875 a b)) (p50686 a b)) (p50737 a b)) (p50739 a b)) (p53928 a b)) (p53936 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c595 a b)) (p13777 a b)) (p22926 a b)) (p24635 a b)) (p53935 a b)) rfl
theorem p53939 : (c9618 a b) * TCGen.eval a b TCGen.b = (c9619 a b) := tc_inv a b (p53938 a b)
theorem p53940 : (c9298 a b) * TCGen.eval a b TCGen.b = (c9341 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c596 a b)) (p19236 a b)) (p2067 a b)) (p2020 a b)) (p14552 a b)) (p14675 a b)) (p50718 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c596 a b)) (p1818 a b)) (p3610 a b)) (p30904 a b)) (p2924 a b)) (p37099 a b)) (p37101 a b)) (p30948 a b)) (p51910 a b)) (p51024 a b)) rfl
theorem p53941 : (c9298 a b) = (c7971 a b) := tc_col_i a b (p53940 a b) (p51026 a b) rfl
theorem p53942 : (c7971 a b) = (c9298 a b) := tc_sym (p53941 a b)
theorem p53943 : (c9298 a b) = (c7971 a b) := tc_sym (p53942 a b)
theorem p53944 : (c7971 a b) = (c9298 a b) := tc_sym (p53943 a b)
theorem p53945 : (c9301 a b) = (c4278 a b) := tc_col a b (p53944 a b) (p50730 a b) (p50719 a b)
theorem p53946 : (c4278 a b) = (c9301 a b) := tc_sym (p53945 a b)
theorem p53947 : (c9301 a b) = (c4278 a b) := tc_sym (p53946 a b)
theorem p53948 : (c4278 a b) = (c9301 a b) := tc_sym (p53947 a b)
theorem p53949 : (c4278 a b) * TCGen.eval a b TCGen.a = (c7971 a b) := tc_cong a b (p53948 a b) (p50729 a b) rfl
theorem p53950 : (c7971 a b) * TCGen.eval a b TCGen.A = (c4278 a b) := tc_inv a b (p53949 a b)
theorem p53951 : (c4278 a b) = (c9301 a b) := tc_sym (p53947 a b)
theorem p53952 : (c6899 a b) = (c9300 a b) := tc_col a b (p53951 a b) (p51797 a b) (p50728 a b)
theorem p53953 : (c9300 a b) = (c6899 a b) := tc_sym (p53952 a b)
theorem p53954 : (c6899 a b) = (c9300 a b) := tc_sym (p53953 a b)
theorem p53955 : (c6900 a b) = (c9299 a b) := tc_col a b (p53954 a b) (p27667 a b) (p50726 a b)
theorem p53956 : (c9299 a b) = (c6900 a b) := tc_sym (p53955 a b)
theorem p53957 : (c6900 a b) = (c9299 a b) := tc_sym (p53956 a b)
theorem p53958 : (c9291 a b) = (c8519 a b) := tc_col a b (p53957 a b) (p51784 a b) (p50724 a b)
theorem p53959 : (c8519 a b) = (c9291 a b) := tc_sym (p53958 a b)
theorem p53960 : (c9291 a b) = (c8519 a b) := tc_sym (p53959 a b)
theorem p53961 : (c8519 a b) = (c9291 a b) := tc_sym (p53960 a b)
theorem p53962 : (c8519 a b) * TCGen.eval a b TCGen.a = (c6900 a b) := tc_cong a b (p53961 a b) (p51785 a b) rfl
theorem p53963 : (c6900 a b) * TCGen.eval a b TCGen.A = (c8519 a b) := tc_inv a b (p53962 a b)
theorem p53964 : (c8519 a b) = (c9291 a b) := tc_sym (p53960 a b)
theorem p53965 : (c8520 a b) = (c9290 a b) := tc_col a b (p53964 a b) (p44237 a b) (p50675 a b)
theorem p53966 : (c9290 a b) = (c8520 a b) := tc_sym (p53965 a b)
theorem p53967 : (c8520 a b) = (c9290 a b) := tc_sym (p53966 a b)
theorem p53968 : (c8520 a b) * TCGen.eval a b TCGen.A = (c3169 a b) := tc_cong a b (p53967 a b) (p50673 a b) rfl
theorem p53969 : (c3169 a b) * TCGen.eval a b TCGen.a = (c8520 a b) := tc_inv a b (p53968 a b)
theorem p53970 : (c5378 a b) * TCGen.eval a b TCGen.B = (c9620 a b) := rfl
theorem p53971 : (c9620 a b) * TCGen.eval a b TCGen.b = (c5378 a b) := tc_inv a b (p53970 a b)
theorem p53972 : (c9620 a b) * TCGen.eval a b TCGen.a = (c9621 a b) := rfl
theorem p53973 : (c9621 a b) * TCGen.eval a b TCGen.A = (c9620 a b) := tc_inv a b (p53972 a b)
theorem p53974 : (c9621 a b) * TCGen.eval a b TCGen.b = (c8565 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c596 a b)) (p19236 a b)) (p2092 a b)) (p20655 a b)) (p53970 a b)) (p53972 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c596 a b)) (p1812 a b)) (p19286 a b)) (p19294 a b)) (p10754 a b)) (p10900 a b)) (p11126 a b)) (p48182 a b)) (p48120 a b)) (p44797 a b)) (p44799 a b)) rfl
theorem p53975 : (c8565 a b) * TCGen.eval a b TCGen.B = (c9621 a b) := tc_inv a b (p53974 a b)
theorem p53976 : (c9337 a b) * TCGen.eval a b TCGen.a = (c9622 a b) := rfl
theorem p53977 : (c9622 a b) * TCGen.eval a b TCGen.A = (c9337 a b) := tc_inv a b (p53976 a b)
theorem p53978 : (c9622 a b) * TCGen.eval a b TCGen.b = (c9623 a b) := rfl
theorem p53979 : (c9623 a b) * TCGen.eval a b TCGen.B = (c9622 a b) := tc_inv a b (p53978 a b)
theorem p53980 : (c9623 a b) * TCGen.eval a b TCGen.A = (c9624 a b) := rfl
theorem p53981 : (c9624 a b) * TCGen.eval a b TCGen.a = (c9623 a b) := tc_inv a b (p53980 a b)
theorem p53982 : (c9624 a b) * TCGen.eval a b TCGen.B = (c9625 a b) := rfl
theorem p53983 : (c9625 a b) * TCGen.eval a b TCGen.b = (c9624 a b) := tc_inv a b (p53982 a b)
theorem p53984 : (c9625 a b) * TCGen.eval a b TCGen.a = (c9626 a b) := rfl
theorem p53985 : (c9626 a b) * TCGen.eval a b TCGen.A = (c9625 a b) := tc_inv a b (p53984 a b)
theorem p53986 : (c9626 a b) * TCGen.eval a b TCGen.b = (c9627 a b) := rfl
theorem p53987 : (c9627 a b) * TCGen.eval a b TCGen.B = (c9626 a b) := tc_inv a b (p53986 a b)
theorem p53988 : (c9627 a b) * TCGen.eval a b TCGen.A = (c9628 a b) := rfl
theorem p53989 : (c9628 a b) * TCGen.eval a b TCGen.a = (c9627 a b) := tc_inv a b (p53988 a b)
theorem p53990 : (c9628 a b) * TCGen.eval a b TCGen.B = (c7202 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c596 a b)) (p19236 a b)) (p2092 a b)) (p2207 a b)) (p51011 a b)) (p53976 a b)) (p53978 a b)) (p53980 a b)) (p53982 a b)) (p53984 a b)) (p53986 a b)) (p53988 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c596 a b)) (p1812 a b)) (p20654 a b)) (p20673 a b)) (p30548 a b)) rfl
theorem p53991 : (c7202 a b) * TCGen.eval a b TCGen.b = (c9628 a b) := tc_inv a b (p53990 a b)
theorem p53992 : (c9620 a b) * TCGen.eval a b TCGen.B = (c8306 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c596 a b)) (p19236 a b)) (p2066 a b)) (p2064 a b)) (p45188 a b)) (p20655 a b)) (p53970 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c596 a b)) (p1812 a b)) (p1814 a b)) (p3609 a b)) (p2328 a b)) (p2326 a b)) (p39533 a b)) (p39529 a b)) (p19173 a b)) (p45728 a b)) rfl
theorem p53993 : (c8306 a b) * TCGen.eval a b TCGen.b = (c9620 a b) := tc_inv a b (p53992 a b)
theorem p53994 : (c5384 a b) * TCGen.eval a b TCGen.B = (c7207 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p20654 a b)) (p20673 a b)) (p20675 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p1814 a b)) (p30904 a b)) (p2925 a b)) (p30951 a b)) rfl
theorem p53995 : (c5384 a b) = (c8692 a b) := tc_col_i a b (p53994 a b) (p45579 a b) rfl
theorem p53996 : (c8692 a b) = (c5384 a b) := tc_sym (p53995 a b)
theorem p53997 : (c5384 a b) = (c8692 a b) := tc_sym (p53996 a b)
theorem p53998 : (c5384 a b) * TCGen.eval a b TCGen.a = (c8693 a b) := tc_cong a b (p53997 a b) (p45581 a b) rfl
theorem p53999 : (c8693 a b) * TCGen.eval a b TCGen.A = (c5384 a b) := tc_inv a b (p53998 a b)
theorem p54000 : (c5384 a b) = (c8692 a b) := tc_sym (p53996 a b)
theorem p54001 : (c5383 a b) = (c9440 a b) := tc_col a b (p54000 a b) (p20676 a b) (p52169 a b)
theorem p54002 : (c9440 a b) = (c5383 a b) := tc_sym (p54001 a b)
theorem p54003 : (c5384 a b) = (c8692 a b) := tc_sym (p53996 a b)
theorem p54004 : (c5384 a b) * TCGen.eval a b TCGen.B = (c7207 a b) := tc_cong a b (p54003 a b) (p45580 a b) rfl
theorem p54005 : (c7207 a b) * TCGen.eval a b TCGen.b = (c5384 a b) := tc_inv a b (p54004 a b)
theorem p54006 : (c5383 a b) = (c9440 a b) := tc_sym (p54002 a b)
theorem p54007 : (c7202 a b) = (c8694 a b) := tc_col a b (p54006 a b) (p30548 a b) (p52167 a b)
theorem p54008 : (c8694 a b) = (c7202 a b) := tc_sym (p54007 a b)
theorem p54009 : (c7202 a b) = (c8694 a b) := tc_sym (p54008 a b)
theorem p54010 : (c7202 a b) * TCGen.eval a b TCGen.A = (c8693 a b) := tc_cong a b (p54009 a b) (p45584 a b) rfl
theorem p54011 : (c8693 a b) * TCGen.eval a b TCGen.a = (c7202 a b) := tc_inv a b (p54010 a b)
theorem p54012 : (c7202 a b) = (c8694 a b) := tc_sym (p54008 a b)
theorem p54013 : (c9628 a b) = (c1311 a b) := tc_col a b (p54012 a b) (p53991 a b) (p45585 a b)
theorem p54014 : (c1311 a b) = (c9628 a b) := tc_sym (p54013 a b)
theorem p54015 : (c9628 a b) = (c1311 a b) := tc_sym (p54014 a b)
theorem p54016 : (c1311 a b) = (c9628 a b) := tc_sym (p54015 a b)
theorem p54017 : (c1310 a b) = (c9627 a b) := tc_col a b (p54016 a b) (p3916 a b) (p53989 a b)
theorem p54018 : (c9627 a b) = (c1310 a b) := tc_sym (p54017 a b)
theorem p54019 : (c1311 a b) = (c9628 a b) := tc_sym (p54015 a b)
theorem p54020 : (c1311 a b) * TCGen.eval a b TCGen.B = (c7202 a b) := tc_cong a b (p54019 a b) (p53990 a b) rfl
theorem p54021 : (c7202 a b) * TCGen.eval a b TCGen.b = (c1311 a b) := tc_inv a b (p54020 a b)
theorem p54022 : (c1310 a b) = (c9627 a b) := tc_sym (p54018 a b)
theorem p54023 : (c1309 a b) = (c9626 a b) := tc_col a b (p54022 a b) (p3914 a b) (p53987 a b)
theorem p54024 : (c9626 a b) = (c1309 a b) := tc_sym (p54023 a b)
theorem p54025 : (c1309 a b) = (c9626 a b) := tc_sym (p54024 a b)
theorem p54026 : (c786 a b) = (c9625 a b) := tc_col a b (p54025 a b) (p3912 a b) (p53985 a b)
theorem p54027 : (c9625 a b) = (c786 a b) := tc_sym (p54026 a b)
theorem p54028 : (c786 a b) = (c9625 a b) := tc_sym (p54027 a b)
theorem p54029 : (c1392 a b) = (c9624 a b) := tc_col a b (p54028 a b) (p4621 a b) (p53983 a b)
theorem p54030 : (c9624 a b) = (c1392 a b) := tc_sym (p54029 a b)
theorem p54031 : (c1392 a b) = (c9624 a b) := tc_sym (p54030 a b)
theorem p54032 : (c1480 a b) = (c9623 a b) := tc_col a b (p54031 a b) (p4616 a b) (p53981 a b)
theorem p54033 : (c9623 a b) = (c1480 a b) := tc_sym (p54032 a b)
theorem p54034 : (c1480 a b) = (c9623 a b) := tc_sym (p54033 a b)
theorem p54035 : (c1517 a b) = (c9622 a b) := tc_col a b (p54034 a b) (p4638 a b) (p53979 a b)
theorem p54036 : (c9622 a b) = (c1517 a b) := tc_sym (p54035 a b)
theorem p54037 : (c1517 a b) = (c9622 a b) := tc_sym (p54036 a b)
theorem p54038 : (c2190 a b) = (c9337 a b) := tc_col a b (p54037 a b) (p22228 a b) (p53977 a b)
theorem p54039 : (c9337 a b) = (c2190 a b) := tc_sym (p54038 a b)
theorem p54040 : (c2190 a b) = (c9337 a b) := tc_sym (p54039 a b)
theorem p54041 : (c2190 a b) * TCGen.eval a b TCGen.b = (c747 a b) := tc_cong a b (p54040 a b) (p51010 a b) rfl
theorem p54042 : (c747 a b) * TCGen.eval a b TCGen.B = (c2190 a b) := tc_inv a b (p54041 a b)
theorem p54043 : (c2190 a b) = (c9337 a b) := tc_sym (p54039 a b)
theorem p54044 : (c9465 a b) = (c9336 a b) := tc_col a b (p54043 a b) (p52251 a b) (p51009 a b)
theorem p54045 : (c9336 a b) = (c9465 a b) := tc_sym (p54044 a b)
theorem p54046 : (c9465 a b) = (c9336 a b) := tc_sym (p54045 a b)
theorem p54047 : (c9336 a b) = (c9465 a b) := tc_sym (p54046 a b)
theorem p54048 : (c9336 a b) * TCGen.eval a b TCGen.a = (c9464 a b) := tc_cong a b (p54047 a b) (p52249 a b) rfl
theorem p54049 : (c9464 a b) * TCGen.eval a b TCGen.A = (c9336 a b) := tc_inv a b (p54048 a b)
theorem p54050 : (c9336 a b) = (c9465 a b) := tc_sym (p54046 a b)
theorem p54051 : (c9336 a b) * TCGen.eval a b TCGen.b = (c2190 a b) := tc_cong a b (p54050 a b) (p52250 a b) rfl
theorem p54052 : (c2190 a b) * TCGen.eval a b TCGen.B = (c9336 a b) := tc_inv a b (p54051 a b)
theorem p54053 : (c5810 a b) * TCGen.eval a b TCGen.B = (c4077 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p20654 a b)) (p2234 a b)) (p50885 a b)) (p25167 a b)) (p23261 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p1814 a b)) (p30904 a b)) (p2924 a b)) (p3704 a b)) (p46825 a b)) (p13894 a b)) rfl
theorem p54054 : (c4077 a b) * TCGen.eval a b TCGen.b = (c5810 a b) := tc_inv a b (p54053 a b)
theorem p54055 : (c4352 a b) * TCGen.eval a b TCGen.a = (c7201 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p20654 a b)) (p2234 a b)) (p50882 a b)) (p25162 a b)) (p25161 a b)) (p50875 a b)) (p14876 a b)) (p14874 a b)) (p14873 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p20654 a b)) (p20673 a b)) (p30548 a b)) (p54010 a b)) (p54011 a b)) (p30546 a b)) rfl
theorem p54056 : (c4352 a b) = (c8959 a b) := tc_col_i a b (p54055 a b) (p47787 a b) rfl
theorem p54057 : (c8959 a b) = (c4352 a b) := tc_sym (p54056 a b)
theorem p54058 : (c4352 a b) = (c8959 a b) := tc_sym (p54057 a b)
theorem p54059 : (c4352 a b) * TCGen.eval a b TCGen.a = (c7201 a b) := tc_cong a b (p54058 a b) (p47786 a b) rfl
theorem p54060 : (c7201 a b) * TCGen.eval a b TCGen.A = (c4352 a b) := tc_inv a b (p54059 a b)
theorem p54061 : (c4352 a b) = (c8959 a b) := tc_sym (p54057 a b)
theorem p54062 : (c9302 a b) = (c8958 a b) := tc_col a b (p54061 a b) (p50778 a b) (p47785 a b)
theorem p54063 : (c8958 a b) = (c9302 a b) := tc_sym (p54062 a b)
theorem p54064 : (c9302 a b) = (c8958 a b) := tc_sym (p54063 a b)
theorem p54065 : (c8958 a b) = (c9302 a b) := tc_sym (p54064 a b)
theorem p54066 : (c8958 a b) * TCGen.eval a b TCGen.a = (c9303 a b) := tc_cong a b (p54065 a b) (p50739 a b) rfl
theorem p54067 : (c9303 a b) * TCGen.eval a b TCGen.A = (c8958 a b) := tc_inv a b (p54066 a b)
theorem p54068 : (c8958 a b) = (c9302 a b) := tc_sym (p54064 a b)
theorem p54069 : (c8958 a b) * TCGen.eval a b TCGen.b = (c9201 a b) := tc_cong a b (p54068 a b) (p50738 a b) rfl
theorem p54070 : (c9201 a b) * TCGen.eval a b TCGen.B = (c8958 a b) := tc_inv a b (p54069 a b)
theorem p54071 : (c8958 a b) = (c9302 a b) := tc_sym (p54064 a b)
theorem p54072 : (c8958 a b) * TCGen.eval a b TCGen.B = (c4352 a b) := tc_cong a b (p54071 a b) (p50777 a b) rfl
theorem p54073 : (c4352 a b) * TCGen.eval a b TCGen.b = (c8958 a b) := tc_inv a b (p54072 a b)
theorem p54074 : (c6360 a b) * TCGen.eval a b TCGen.a = (c9629 a b) := rfl
theorem p54075 : (c9629 a b) * TCGen.eval a b TCGen.A = (c6360 a b) := tc_inv a b (p54074 a b)
theorem p54076 : (c9629 a b) * TCGen.eval a b TCGen.a = (c9630 a b) := rfl
theorem p54077 : (c9630 a b) * TCGen.eval a b TCGen.A = (c9629 a b) := tc_inv a b (p54076 a b)
theorem p54078 : (c9630 a b) * TCGen.eval a b TCGen.b = (c2925 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p20654 a b)) (p2234 a b)) (p50882 a b)) (p25163 a b)) (p54074 a b)) (p54076 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p1813 a b)) (p1818 a b)) (p2328 a b)) (p19552 a b)) (p4136 a b)) (p8597 a b)) (p9331 a b)) (p20894 a b)) (p20896 a b)) rfl
theorem p54079 : (c2925 a b) * TCGen.eval a b TCGen.B = (c9630 a b) := tc_inv a b (p54078 a b)
theorem p54080 : (c6361 a b) * TCGen.eval a b TCGen.A = (c9631 a b) := rfl
theorem p54081 : (c9631 a b) * TCGen.eval a b TCGen.a = (c6361 a b) := tc_inv a b (p54080 a b)
theorem p54083 : (c9630 a b) * TCGen.eval a b TCGen.B = (c6792 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p20654 a b)) (p2234 a b)) (p50885 a b)) (p25166 a b)) (p54074 a b)) (p54076 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p1814 a b)) (p3609 a b)) (p2328 a b)) (p19552 a b)) (p28765 a b)) (p28761 a b)) (p9331 a b)) (p20894 a b)) (p36312 a b)) rfl
theorem p54084 : (c6792 a b) * TCGen.eval a b TCGen.b = (c9630 a b) := tc_inv a b (p54083 a b)
theorem p54085 : (c6526 a b) * TCGen.eval a b TCGen.a = (c9632 a b) := rfl
theorem p54086 : (c9632 a b) * TCGen.eval a b TCGen.A = (c6526 a b) := tc_inv a b (p54085 a b)
theorem p54087 : (c9632 a b) * TCGen.eval a b TCGen.b = (c9633 a b) := rfl
theorem p54088 : (c9633 a b) * TCGen.eval a b TCGen.B = (c9632 a b) := tc_inv a b (p54087 a b)
theorem p54089 : (c9633 a b) * TCGen.eval a b TCGen.a = (c9634 a b) := rfl
theorem p54090 : (c9634 a b) * TCGen.eval a b TCGen.A = (c9633 a b) := tc_inv a b (p54089 a b)
theorem p54091 : (c9634 a b) * TCGen.eval a b TCGen.B = (c3451 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p20654 a b)) (p7415 a b)) (p2111 a b)) (p2158 a b)) (p21254 a b)) (p49610 a b)) (p7073 a b)) (p28857 a b)) (p54085 a b)) (p54087 a b)) (p54089 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p1814 a b)) (p30904 a b)) (p3612 a b)) (p30921 a b)) rfl
theorem p54092 : (c3451 a b) * TCGen.eval a b TCGen.b = (c9634 a b) := tc_inv a b (p54091 a b)
theorem p54093 : (c8929 a b) * TCGen.eval a b TCGen.a = (c9635 a b) := rfl
theorem p54095 : (c9635 a b) * TCGen.eval a b TCGen.b = (c9339 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p20654 a b)) (p7415 a b)) (p7411 a b)) (p40608 a b)) (p40620 a b)) (p51360 a b)) (p51356 a b)) (p47667 a b)) (p54093 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p1813 a b)) (p19236 a b)) (p2066 a b)) (p34259 a b)) (p4030 a b)) (p51016 a b)) rfl
theorem p54097 : (c5385 a b) * TCGen.eval a b TCGen.b = (c9163 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p20654 a b)) (p7415 a b)) (p2110 a b)) (p21247 a b)) (p20675 a b)) (p20677 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c597 a b)) (p1813 a b)) (p1818 a b)) (p3610 a b)) (p30904 a b)) (p3612 a b)) (p45297 a b)) (p2928 a b)) (p30951 a b)) (p49436 a b)) rfl
theorem p54098 : (c5385 a b) = (c9538 a b) := tc_col_i a b (p54097 a b) (p53020 a b) rfl
theorem p54099 : (c9538 a b) = (c5385 a b) := tc_sym (p54098 a b)
theorem p54100 : (c5385 a b) = (c9538 a b) := tc_sym (p54099 a b)
theorem p54101 : (c5385 a b) * TCGen.eval a b TCGen.A = (c9536 a b) := tc_cong a b (p54100 a b) (p53018 a b) rfl
theorem p54102 : (c9536 a b) * TCGen.eval a b TCGen.a = (c5385 a b) := tc_inv a b (p54101 a b)
theorem p54103 : (c5385 a b) = (c9538 a b) := tc_sym (p54099 a b)
theorem p54104 : (c5385 a b) * TCGen.eval a b TCGen.b = (c9163 a b) := tc_cong a b (p54103 a b) (p53019 a b) rfl
theorem p54105 : (c9163 a b) * TCGen.eval a b TCGen.B = (c5385 a b) := tc_inv a b (p54104 a b)
theorem p54106 : (c5810 a b) * TCGen.eval a b TCGen.a = (c9631 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c598 a b)) (p3606 a b)) (p2921 a b)) (p3704 a b)) (p3706 a b)) (p52711 a b)) (p54054 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c598 a b)) (p1815 a b)) (p19286 a b)) (p2237 a b)) (p50885 a b)) (p54080 a b)) rfl
theorem p54107 : (c9631 a b) * TCGen.eval a b TCGen.A = (c5810 a b) := tc_inv a b (p54106 a b)
theorem p54108 : (c3451 a b) * TCGen.eval a b TCGen.B = (c9636 a b) := rfl
theorem p54109 : (c9636 a b) * TCGen.eval a b TCGen.b = (c3451 a b) := tc_inv a b (p54108 a b)
theorem p54110 : (c9636 a b) * TCGen.eval a b TCGen.a = (c7625 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c598 a b)) (p3606 a b)) (p2921 a b)) (p2923 a b)) (p3612 a b)) (p10983 a b)) (p10985 a b)) (p11899 a b)) (p54108 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c598 a b)) (p3609 a b)) (p2328 a b)) (p19552 a b)) (p19574 a b)) (p28695 a b)) (p28690 a b)) (p34221 a b)) rfl
theorem p54112 : (c7928 a b) * TCGen.eval a b TCGen.a = (c987 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c599 a b)) (p3940 a b)) (p28695 a b)) (p4341 a b)) (p38078 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c599 a b)) (p3610 a b)) (p30904 a b)) (p3612 a b)) rfl
theorem p54113 : (c7928 a b) = (c3451 a b) := tc_col_i a b (p54112 a b) (p30921 a b) rfl
theorem p54114 : (c3451 a b) = (c7928 a b) := tc_sym (p54113 a b)
theorem p54115 : (c7928 a b) = (c3451 a b) := tc_sym (p54114 a b)
theorem p54116 : (c3451 a b) = (c7928 a b) := tc_sym (p54115 a b)
theorem p54117 : (c3395 a b) = (c7965 a b) := tc_col a b (p54116 a b) (p11900 a b) (p39592 a b)
theorem p54118 : (c7965 a b) = (c3395 a b) := tc_sym (p54117 a b)
theorem p54119 : (c3451 a b) = (c7928 a b) := tc_sym (p54115 a b)
theorem p54120 : (c9634 a b) = (c6569 a b) := tc_col a b (p54119 a b) (p54092 a b) (p42852 a b)
theorem p54121 : (c6569 a b) = (c9634 a b) := tc_sym (p54120 a b)
theorem p54122 : (c9634 a b) = (c6569 a b) := tc_sym (p54121 a b)
theorem p54123 : (c3451 a b) = (c7928 a b) := tc_sym (p54115 a b)
theorem p54124 : (c9636 a b) = (c1448 a b) := tc_col a b (p54123 a b) (p54108 a b) (p38079 a b)
theorem p54125 : (c1448 a b) = (c9636 a b) := tc_sym (p54124 a b)
theorem p54126 : (c9636 a b) = (c1448 a b) := tc_sym (p54125 a b)
theorem p54127 : (c3395 a b) = (c7965 a b) := tc_sym (p54118 a b)
theorem p54128 : (c3395 a b) * TCGen.eval a b TCGen.b = (c7966 a b) := tc_cong a b (p54127 a b) (p39594 a b) rfl
theorem p54129 : (c7966 a b) * TCGen.eval a b TCGen.B = (c3395 a b) := tc_inv a b (p54128 a b)
theorem p54130 : (c6569 a b) = (c9634 a b) := tc_sym (p54122 a b)
theorem p54131 : (c6569 a b) * TCGen.eval a b TCGen.A = (c9633 a b) := tc_cong a b (p54130 a b) (p54090 a b) rfl
theorem p54132 : (c9633 a b) * TCGen.eval a b TCGen.a = (c6569 a b) := tc_inv a b (p54131 a b)
theorem p54133 : (c6569 a b) = (c9634 a b) := tc_sym (p54122 a b)
theorem p54134 : (c6569 a b) * TCGen.eval a b TCGen.B = (c3451 a b) := tc_cong a b (p54133 a b) (p54091 a b) rfl
theorem p54135 : (c3451 a b) * TCGen.eval a b TCGen.b = (c6569 a b) := tc_inv a b (p54134 a b)
theorem p54136 : (c1448 a b) = (c9636 a b) := tc_sym (p54126 a b)
theorem p54137 : (c6561 a b) = (c7625 a b) := tc_col a b (p54136 a b) (p26295 a b) (p54110 a b)
theorem p54138 : (c7625 a b) = (c6561 a b) := tc_sym (p54137 a b)
theorem p54139 : (c1448 a b) = (c9636 a b) := tc_sym (p54126 a b)
theorem p54140 : (c1448 a b) * TCGen.eval a b TCGen.b = (c3451 a b) := tc_cong a b (p54139 a b) (p54109 a b) rfl
theorem p54141 : (c3451 a b) * TCGen.eval a b TCGen.B = (c1448 a b) := tc_inv a b (p54140 a b)
theorem p54142 : (c6561 a b) = (c7625 a b) := tc_sym (p54138 a b)
theorem p54143 : (c6561 a b) * TCGen.eval a b TCGen.a = (c2871 a b) := tc_cong a b (p54142 a b) (p34222 a b) rfl
theorem p54144 : (c2871 a b) * TCGen.eval a b TCGen.A = (c6561 a b) := tc_inv a b (p54143 a b)
theorem p54145 : (c6561 a b) = (c7625 a b) := tc_sym (p54138 a b)
theorem p54146 : (c6562 a b) = (c7626 a b) := tc_col a b (p54145 a b) (p26297 a b) (p33585 a b)
theorem p54147 : (c7626 a b) = (c6562 a b) := tc_sym (p54146 a b)
theorem p54148 : (c6562 a b) = (c7626 a b) := tc_sym (p54147 a b)
theorem p54149 : (c6562 a b) * TCGen.eval a b TCGen.a = (c7627 a b) := tc_cong a b (p54148 a b) (p33587 a b) rfl
theorem p54150 : (c7627 a b) * TCGen.eval a b TCGen.A = (c6562 a b) := tc_inv a b (p54149 a b)
theorem p54151 : (c6562 a b) = (c7626 a b) := tc_sym (p54147 a b)
theorem p54152 : (c7124 a b) = (c7825 a b) := tc_col a b (p54151 a b) (p29546 a b) (p39327 a b)
theorem p54153 : (c7825 a b) = (c7124 a b) := tc_sym (p54152 a b)
theorem p54154 : (c7124 a b) = (c7825 a b) := tc_sym (p54153 a b)
theorem p54155 : (c7124 a b) * TCGen.eval a b TCGen.A = (c5342 a b) := tc_cong a b (p54154 a b) (p38694 a b) rfl
theorem p54156 : (c5342 a b) * TCGen.eval a b TCGen.a = (c7124 a b) := tc_inv a b (p54155 a b)
theorem p54157 : (c9630 a b) * TCGen.eval a b TCGen.a = (c9637 a b) := rfl
theorem p54159 : (c9637 a b) * TCGen.eval a b TCGen.a = (c6360 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c599 a b)) (p3940 a b)) (p19573 a b)) (p28765 a b)) (p28761 a b)) (p9472 a b)) (p36340 a b)) (p36312 a b)) (p54084 a b)) (p54157 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c599 a b)) (p3610 a b)) (p1815 a b)) (p19286 a b)) (p2237 a b)) (p50885 a b)) (p25166 a b)) rfl
theorem p54160 : (c6360 a b) * TCGen.eval a b TCGen.A = (c9637 a b) := tc_inv a b (p54159 a b)
theorem p54161 : (c2218 a b) * TCGen.eval a b TCGen.a = (c9217 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c601 a b)) (p6814 a b)) (p541 a b)) (p6195 a b)) (p6348 a b)) (p6350 a b)) (p6986 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c601 a b)) (p1978 a b)) (p17633 a b)) (p37866 a b)) (p43556 a b)) (p50013 a b)) rfl
theorem p54162 : (c2218 a b) = (c9216 a b) := tc_col_i a b (p54161 a b) (p50011 a b) rfl
theorem p54163 : (c9216 a b) = (c2218 a b) := tc_sym (p54162 a b)
theorem p54164 : (c2218 a b) = (c9216 a b) := tc_sym (p54163 a b)
theorem p54165 : (c2218 a b) * TCGen.eval a b TCGen.a = (c9217 a b) := tc_cong a b (p54164 a b) (p50010 a b) rfl
theorem p54166 : (c9217 a b) * TCGen.eval a b TCGen.A = (c2218 a b) := tc_inv a b (p54165 a b)
theorem p54167 : (c2218 a b) = (c9216 a b) := tc_sym (p54163 a b)
theorem p54168 : (c2218 a b) * TCGen.eval a b TCGen.A = (c7808 a b) := tc_cong a b (p54167 a b) (p53330 a b) rfl
theorem p54169 : (c7808 a b) * TCGen.eval a b TCGen.a = (c2218 a b) := tc_inv a b (p54168 a b)
theorem p54170 : (c9217 a b) * TCGen.eval a b TCGen.B = (c3731 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c601 a b)) (p6814 a b)) (p6811 a b)) (p6798 a b)) (p6348 a b)) (p6834 a b)) (p24046 a b)) (p54165 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c601 a b)) (p6933 a b)) (p17591 a b)) (p37866 a b)) (p12352 a b)) rfl
theorem p54171 : (c9217 a b) = (c9223 a b) := tc_col_i a b (p54170 a b) (p50027 a b) rfl
theorem p54172 : (c9223 a b) = (c9217 a b) := tc_sym (p54171 a b)
theorem p54173 : (c9217 a b) = (c9223 a b) := tc_sym (p54172 a b)
theorem p54174 : (c7809 a b) = (c9567 a b) := tc_col a b (p54173 a b) (p53327 a b) (p53290 a b)
theorem p54175 : (c9567 a b) = (c7809 a b) := tc_sym (p54174 a b)
theorem p54179 : (c9217 a b) = (c9223 a b) := tc_sym (p54172 a b)
theorem p54180 : (c9217 a b) * TCGen.eval a b TCGen.B = (c3731 a b) := tc_cong a b (p54179 a b) (p50026 a b) rfl
theorem p54181 : (c3731 a b) * TCGen.eval a b TCGen.b = (c9217 a b) := tc_inv a b (p54180 a b)
theorem p54182 : (c7809 a b) = (c9567 a b) := tc_sym (p54175 a b)
theorem p54183 : (c7808 a b) = (c9221 a b) := tc_col a b (p54182 a b) (p37376 a b) (p53292 a b)
theorem p54184 : (c9221 a b) = (c7808 a b) := tc_sym (p54183 a b)
theorem p54185 : (c7808 a b) = (c9221 a b) := tc_sym (p54184 a b)
theorem p54186 : (c7808 a b) * TCGen.eval a b TCGen.b = (c6496 a b) := tc_cong a b (p54185 a b) (p50223 a b) rfl
theorem p54187 : (c6496 a b) * TCGen.eval a b TCGen.B = (c7808 a b) := tc_inv a b (p54186 a b)
theorem p54188 : (c7060 a b) * TCGen.eval a b TCGen.b = (c5568 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c603 a b)) (p1830 a b)) (p1832 a b)) (p6347 a b)) (p7487 a b)) (p7576 a b)) (p36070 a b)) (p43704 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c603 a b)) (p6798 a b)) (p6194 a b)) (p539 a b)) (p26750 a b)) (p26758 a b)) (p41459 a b)) (p28669 a b)) (p21765 a b)) rfl
theorem p54189 : (c5568 a b) * TCGen.eval a b TCGen.B = (c7060 a b) := tc_inv a b (p54188 a b)
theorem p54190 : (c1852 a b) * TCGen.eval a b TCGen.a = (c9638 a b) := rfl
theorem p54191 : (c9638 a b) * TCGen.eval a b TCGen.A = (c1852 a b) := tc_inv a b (p54190 a b)
theorem p54192 : (c9638 a b) * TCGen.eval a b TCGen.b = (c9639 a b) := rfl
theorem p54193 : (c9639 a b) * TCGen.eval a b TCGen.B = (c9638 a b) := tc_inv a b (p54192 a b)
theorem p54194 : (c9639 a b) * TCGen.eval a b TCGen.a = (c9136 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c603 a b)) (p1830 a b)) (p17683 a b)) (p5727 a b)) (p5905 a b)) (p54190 a b)) (p54192 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c603 a b)) (p6812 a b)) (p6815 a b)) (p1978 a b)) (p6826 a b)) (p2244 a b)) (p2246 a b)) (p43969 a b)) (p43955 a b)) (p49359 a b)) rfl
theorem p54195 : (c9136 a b) * TCGen.eval a b TCGen.A = (c9639 a b) := tc_inv a b (p54194 a b)
theorem p54196 : (c7048 a b) * TCGen.eval a b TCGen.b = (c9640 a b) := rfl
theorem p54197 : (c9640 a b) * TCGen.eval a b TCGen.B = (c7048 a b) := tc_inv a b (p54196 a b)
theorem p54198 : (c9640 a b) * TCGen.eval a b TCGen.a = (c9641 a b) := rfl
theorem p54199 : (c9641 a b) * TCGen.eval a b TCGen.A = (c9640 a b) := tc_inv a b (p54198 a b)
theorem p54200 : (c9641 a b) * TCGen.eval a b TCGen.b = (c9632 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c603 a b)) (p1830 a b)) (p17683 a b)) (p5726 a b)) (p5903 a b)) (p5448 a b)) (p6026 a b)) (p38717 a b)) (p54196 a b)) (p54198 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c603 a b)) (p6798 a b)) (p6348 a b)) (p6834 a b)) (p28869 a b)) (p28857 a b)) (p54085 a b)) rfl
theorem p54201 : (c9632 a b) * TCGen.eval a b TCGen.B = (c9641 a b) := tc_inv a b (p54200 a b)
theorem p54202 : (c1853 a b) * TCGen.eval a b TCGen.B = (c1841 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c603 a b)) (p1830 a b)) (p17643 a b)) (p5917 a b)) (p5915 a b)) (p5727 a b)) (p5905 a b)) (p5757 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c603 a b)) (p6812 a b)) (p541 a b)) (p6195 a b)) (p6744 a b)) (p6742 a b)) (p13228 a b)) (p13225 a b)) (p17733 a b)) rfl
theorem p54203 : (c1853 a b) = (c1842 a b) := tc_col_i a b (p54202 a b) (p5731 a b) rfl
theorem p54204 : (c1842 a b) = (c1853 a b) := tc_sym (p54203 a b)
theorem p54205 : (c1853 a b) = (c1842 a b) := tc_sym (p54204 a b)
theorem p54206 : (c1842 a b) = (c1853 a b) := tc_sym (p54205 a b)
theorem p54207 : (c1843 a b) = (c1854 a b) := tc_col a b (p54206 a b) (p5733 a b) (p5759 a b)
theorem p54208 : (c1854 a b) = (c1843 a b) := tc_sym (p54207 a b)
theorem p54212 : (c1842 a b) = (c1853 a b) := tc_sym (p54205 a b)
theorem p54213 : (c1842 a b) * TCGen.eval a b TCGen.b = (c1852 a b) := tc_cong a b (p54212 a b) (p5758 a b) rfl
theorem p54214 : (c1852 a b) * TCGen.eval a b TCGen.B = (c1842 a b) := tc_inv a b (p54213 a b)
theorem p54215 : (c1843 a b) = (c1854 a b) := tc_sym (p54208 a b)
theorem p54216 : (c1844 a b) = (c1855 a b) := tc_col a b (p54215 a b) (p5735 a b) (p5761 a b)
theorem p54217 : (c1855 a b) = (c1844 a b) := tc_sym (p54216 a b)
theorem p54218 : (c1844 a b) = (c1855 a b) := tc_sym (p54217 a b)
theorem p54219 : (c1844 a b) * TCGen.eval a b TCGen.B = (c1856 a b) := tc_cong a b (p54218 a b) (p5763 a b) rfl
theorem p54220 : (c1856 a b) * TCGen.eval a b TCGen.b = (c1844 a b) := tc_inv a b (p54219 a b)
theorem p54221 : (c2358 a b) * TCGen.eval a b TCGen.b = (c9642 a b) := rfl
theorem p54222 : (c9642 a b) * TCGen.eval a b TCGen.B = (c2358 a b) := tc_inv a b (p54221 a b)
theorem p54223 : (c9642 a b) * TCGen.eval a b TCGen.a = (c9127 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c604 a b)) (p1832 a b)) (p6347 a b)) (p7487 a b)) (p7576 a b)) (p7578 a b)) (p54221 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c604 a b)) (p17643 a b)) (p5917 a b)) (p17649 a b)) (p42003 a b)) (p49193 a b)) rfl
theorem p54225 : (c6903 a b) * TCGen.eval a b TCGen.a = (c9643 a b) := rfl
theorem p54226 : (c9643 a b) * TCGen.eval a b TCGen.A = (c6903 a b) := tc_inv a b (p54225 a b)
theorem p54227 : (c9643 a b) * TCGen.eval a b TCGen.B = (c9644 a b) := rfl
theorem p54229 : (c9644 a b) * TCGen.eval a b TCGen.B = (c2412 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c604 a b)) (p1832 a b)) (p6370 a b)) (p6756 a b)) (p7576 a b)) (p36073 a b)) (p38948 a b)) (p54225 a b)) (p54227 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c604 a b)) (p17683 a b)) (p5914 a b)) (p17649 a b)) rfl
theorem p54230 : (c2412 a b) * TCGen.eval a b TCGen.b = (c9644 a b) := tc_inv a b (p54229 a b)
theorem p54231 : (c5559 a b) * TCGen.eval a b TCGen.b = (c9645 a b) := rfl
theorem p54233 : (c9645 a b) * TCGen.eval a b TCGen.a = (c8196 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c604 a b)) (p1832 a b)) (p6347 a b)) (p6345 a b)) (p6341 a b)) (p11957 a b)) (p21521 a b)) (p21746 a b)) (p54231 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c604 a b)) (p17643 a b)) (p5918 a b)) (p3398 a b)) (p17565 a b)) (p17567 a b)) (p41826 a b)) (p41868 a b)) rfl
theorem p54234 : (c8196 a b) * TCGen.eval a b TCGen.A = (c9645 a b) := tc_inv a b (p54233 a b)
theorem p54235 : (c6199 a b) * TCGen.eval a b TCGen.A = (c9646 a b) := rfl
theorem p54236 : (c9646 a b) * TCGen.eval a b TCGen.a = (c6199 a b) := tc_inv a b (p54235 a b)
theorem p54237 : (c9646 a b) * TCGen.eval a b TCGen.B = (c9647 a b) := rfl
theorem p54238 : (c9647 a b) * TCGen.eval a b TCGen.b = (c9646 a b) := tc_inv a b (p54237 a b)
theorem p54239 : (c9647 a b) * TCGen.eval a b TCGen.a = (c9648 a b) := rfl
theorem p54240 : (c9648 a b) * TCGen.eval a b TCGen.A = (c9647 a b) := tc_inv a b (p54239 a b)
theorem p54241 : (c9648 a b) * TCGen.eval a b TCGen.b = (c9649 a b) := rfl
theorem p54242 : (c9649 a b) * TCGen.eval a b TCGen.B = (c9648 a b) := tc_inv a b (p54241 a b)
theorem p54243 : (c9649 a b) * TCGen.eval a b TCGen.A = (c9650 a b) := rfl
theorem p54244 : (c9650 a b) * TCGen.eval a b TCGen.a = (c9649 a b) := tc_inv a b (p54243 a b)
theorem p54245 : (c9650 a b) * TCGen.eval a b TCGen.B = (c9651 a b) := rfl
theorem p54246 : (c9651 a b) * TCGen.eval a b TCGen.b = (c9650 a b) := tc_inv a b (p54245 a b)
theorem p54247 : (c9651 a b) * TCGen.eval a b TCGen.a = (c1852 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c604 a b)) (p1832 a b)) (p6347 a b)) (p6345 a b)) (p7495 a b)) (p24628 a b)) (p24630 a b)) (p54235 a b)) (p54237 a b)) (p54239 a b)) (p54241 a b)) (p54243 a b)) (p54245 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c604 a b)) (p17683 a b)) (p5727 a b)) (p5905 a b)) rfl
theorem p54248 : (c1852 a b) * TCGen.eval a b TCGen.A = (c9651 a b) := tc_inv a b (p54247 a b)
theorem p54249 : (c5082 a b) * TCGen.eval a b TCGen.a = (c9652 a b) := rfl
theorem p54250 : (c9652 a b) * TCGen.eval a b TCGen.A = (c5082 a b) := tc_inv a b (p54249 a b)
theorem p54251 : (c9652 a b) * TCGen.eval a b TCGen.a = (c6195 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c605 a b)) (p6254 a b)) (p6792 a b)) (p6798 a b)) (p6348 a b)) (p28910 a b)) (p28939 a b)) (p54249 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c605 a b)) (p6347 a b)) (p6345 a b)) (p6342 a b)) (p24619 a b)) rfl
theorem p54252 : (c6195 a b) * TCGen.eval a b TCGen.A = (c9652 a b) := tc_inv a b (p54251 a b)
theorem p54253 : (c2284 a b) * TCGen.eval a b TCGen.b = (c9653 a b) := rfl
theorem p54254 : (c9653 a b) * TCGen.eval a b TCGen.B = (c2284 a b) := tc_inv a b (p54253 a b)
theorem p54255 : (c9653 a b) * TCGen.eval a b TCGen.a = (c9654 a b) := rfl
theorem p54256 : (c9654 a b) * TCGen.eval a b TCGen.A = (c9653 a b) := tc_inv a b (p54255 a b)
theorem p54257 : (c9654 a b) * TCGen.eval a b TCGen.b = (c1824 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c605 a b)) (p6254 a b)) (p96 a b)) (p6281 a b)) (p6652 a b)) (p6996 a b)) (p7242 a b)) (p7244 a b)) (p54253 a b)) (p54255 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c605 a b)) (p6370 a b)) (p18041 a b)) (p18047 a b)) (p5138 a b)) (p20434 a b)) (p5635 a b)) rfl
theorem p54258 : (c1824 a b) * TCGen.eval a b TCGen.B = (c9654 a b) := tc_inv a b (p54257 a b)
theorem p54259 : (c5830 a b) * TCGen.eval a b TCGen.b = (c2016 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c605 a b)) (p6254 a b)) (p96 a b)) (p6281 a b)) (p6642 a b)) (p7081 a b)) (p41129 a b)) (p3300 a b)) (p3039 a b)) (p3089 a b)) (p7782 a b)) (p2434 a b)) (p23320 a b)) (p23318 a b)) (path_step a b (path_step a b (path_nil a b (c605 a b)) (p6347 a b)) (p6358 a b)) rfl
theorem p54260 : (c5830 a b) = (c8277 a b) := tc_col_i a b (p54259 a b) (p42365 a b) rfl
theorem p54261 : (c8277 a b) = (c5830 a b) := tc_sym (p54260 a b)
theorem p54262 : (c5830 a b) = (c8277 a b) := tc_sym (p54261 a b)
theorem p54263 : (c5830 a b) * TCGen.eval a b TCGen.a = (c8561 a b) := tc_cong a b (p54262 a b) (p44789 a b) rfl
theorem p54264 : (c8561 a b) * TCGen.eval a b TCGen.A = (c5830 a b) := tc_inv a b (p54263 a b)
theorem p54265 : (c5830 a b) = (c8277 a b) := tc_sym (p54261 a b)
theorem p54266 : (c5830 a b) * TCGen.eval a b TCGen.b = (c2016 a b) := tc_cong a b (p54265 a b) (p42366 a b) rfl
theorem p54267 : (c2016 a b) * TCGen.eval a b TCGen.B = (c5830 a b) := tc_inv a b (p54266 a b)
theorem p54268 : (c5830 a b) = (c8277 a b) := tc_sym (p54261 a b)
theorem p54269 : (c5829 a b) = (c6924 a b) := tc_col a b (p54268 a b) (p23316 a b) (p52432 a b)
theorem p54270 : (c6924 a b) = (c5829 a b) := tc_sym (p54269 a b)
theorem p54271 : (c5829 a b) = (c6924 a b) := tc_sym (p54270 a b)
theorem p54272 : (c5829 a b) * TCGen.eval a b TCGen.a = (c845 a b) := tc_cong a b (p54271 a b) (p52421 a b) rfl
theorem p54273 : (c845 a b) * TCGen.eval a b TCGen.A = (c5829 a b) := tc_inv a b (p54272 a b)
theorem p54274 : (c5829 a b) = (c6924 a b) := tc_sym (p54270 a b)
theorem p54275 : (c5828 a b) = (c6923 a b) := tc_col a b (p54274 a b) (p23314 a b) (p27765 a b)
theorem p54276 : (c6923 a b) = (c5828 a b) := tc_sym (p54275 a b)
theorem p54277 : (c5829 a b) = (c6924 a b) := tc_sym (p54270 a b)
theorem p54278 : (c5829 a b) * TCGen.eval a b TCGen.B = (c2017 a b) := tc_cong a b (p54277 a b) (p42265 a b) rfl
theorem p54279 : (c2017 a b) * TCGen.eval a b TCGen.b = (c5829 a b) := tc_inv a b (p54278 a b)
theorem p54280 : (c5828 a b) = (c6923 a b) := tc_sym (p54276 a b)
theorem p54281 : (c7714 a b) = (c846 a b) := tc_col a b (p54280 a b) (p36156 a b) (p52419 a b)
theorem p54282 : (c846 a b) = (c7714 a b) := tc_sym (p54281 a b)
theorem p54283 : (c7714 a b) = (c846 a b) := tc_sym (p54282 a b)
theorem p54284 : (c846 a b) = (c7714 a b) := tc_sym (p54283 a b)
theorem p54285 : (c846 a b) * TCGen.eval a b TCGen.a = (c5828 a b) := tc_cong a b (p54284 a b) (p36157 a b) rfl
theorem p54286 : (c5828 a b) * TCGen.eval a b TCGen.A = (c846 a b) := tc_inv a b (p54285 a b)
theorem p54287 : (c846 a b) = (c7714 a b) := tc_sym (p54283 a b)
theorem p54288 : (c846 a b) * TCGen.eval a b TCGen.B = (c7713 a b) := tc_cong a b (p54287 a b) (p34126 a b) rfl
theorem p54289 : (c7713 a b) * TCGen.eval a b TCGen.b = (c846 a b) := tc_inv a b (p54288 a b)
theorem p54290 : (c4346 a b) * TCGen.eval a b TCGen.a = (c4732 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c608 a b)) (p1844 a b)) (p2169 a b)) (p14097 a b)) (p10322 a b)) (p19965 a b)) (p10625 a b)) (p19973 a b)) (p14859 a b)) (p14861 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c608 a b)) (p4583 a b)) (p22705 a b)) (p30151 a b)) (p22673 a b)) (p22690 a b)) (p16278 a b)) rfl
theorem p54291 : (c4346 a b) = (c4733 a b) := tc_col_i a b (p54290 a b) (p16275 a b) rfl
theorem p54292 : (c4733 a b) = (c4346 a b) := tc_sym (p54291 a b)
theorem p54293 : (c4346 a b) = (c4733 a b) := tc_sym (p54292 a b)
theorem p54294 : (c4346 a b) * TCGen.eval a b TCGen.a = (c4732 a b) := tc_cong a b (p54293 a b) (p16276 a b) rfl
theorem p54295 : (c4732 a b) * TCGen.eval a b TCGen.A = (c4346 a b) := tc_inv a b (p54294 a b)
theorem p54296 : (c4346 a b) = (c4733 a b) := tc_sym (p54292 a b)
theorem p54297 : (c4347 a b) = (c5785 a b) := tc_col a b (p54296 a b) (p14863 a b) (p23191 a b)
theorem p54298 : (c5785 a b) = (c4347 a b) := tc_sym (p54297 a b)
theorem p54302 : (c4347 a b) = (c5785 a b) := tc_sym (p54298 a b)
theorem p54303 : (c5690 a b) = (c5778 a b) := tc_col a b (p54302 a b) (p35931 a b) (p30663 a b)
theorem p54304 : (c5778 a b) = (c5690 a b) := tc_sym (p54303 a b)
theorem p54305 : (c5690 a b) = (c5778 a b) := tc_sym (p54304 a b)
theorem p54306 : (c5690 a b) * TCGen.eval a b TCGen.A = (c5777 a b) := tc_cong a b (p54305 a b) (p23171 a b) rfl
theorem p54307 : (c5777 a b) * TCGen.eval a b TCGen.a = (c5690 a b) := tc_inv a b (p54306 a b)
theorem p54308 : (c6875 a b) * TCGen.eval a b TCGen.a = (c9655 a b) := rfl
theorem p54309 : (c9655 a b) * TCGen.eval a b TCGen.A = (c6875 a b) := tc_inv a b (p54308 a b)
theorem p54310 : (c9655 a b) * TCGen.eval a b TCGen.a = (c9656 a b) := rfl
theorem p54312 : (c9656 a b) * TCGen.eval a b TCGen.b = (c9657 a b) := rfl
theorem p54314 : (c9657 a b) * TCGen.eval a b TCGen.b = (c7912 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c608 a b)) (p1844 a b)) (p2169 a b)) (p36417 a b)) (p51754 a b)) (p54308 a b)) (p54310 a b)) (p54312 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c608 a b)) (p1841 a b)) (p2093 a b)) (p9903 a b)) (p9900 a b)) (p37062 a b)) (p44865 a b)) (p37629 a b)) (p37906 a b)) rfl
theorem p54315 : (c7912 a b) * TCGen.eval a b TCGen.B = (c9657 a b) := tc_inv a b (p54314 a b)
theorem p54316 : (c9656 a b) * TCGen.eval a b TCGen.B = (c9658 a b) := rfl
theorem p54318 : (c9658 a b) * TCGen.eval a b TCGen.B = (c7912 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c608 a b)) (p1844 a b)) (p2169 a b)) (p6369 a b)) (p38469 a b)) (p54308 a b)) (p54310 a b)) (p54316 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c608 a b)) (p4583 a b)) (p2160 a b)) (p9903 a b)) (p9900 a b)) (p19843 a b)) (p37554 a b)) (p37629 a b)) (p37906 a b)) rfl
theorem p54319 : (c7912 a b) * TCGen.eval a b TCGen.b = (c9658 a b) := tc_inv a b (p54318 a b)
theorem p54320 : (c5644 a b) * TCGen.eval a b TCGen.a = (c9659 a b) := rfl
theorem p54321 : (c9659 a b) * TCGen.eval a b TCGen.A = (c5644 a b) := tc_inv a b (p54320 a b)
theorem p54322 : (c9659 a b) * TCGen.eval a b TCGen.b = (c6633 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c609 a b)) (p1843 a b)) (p4583 a b)) (p2160 a b)) (p2095 a b)) (p2097 a b)) (p22020 a b)) (p54320 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c609 a b)) (p10322 a b)) (p41345 a b)) (p41351 a b)) (p26533 a b)) rfl
theorem p54323 : (c6633 a b) * TCGen.eval a b TCGen.B = (c9659 a b) := tc_inv a b (p54322 a b)
theorem p54324 : (c9659 a b) * TCGen.eval a b TCGen.B = (c9660 a b) := rfl
theorem p54325 : (c9660 a b) * TCGen.eval a b TCGen.b = (c9659 a b) := tc_inv a b (p54324 a b)
theorem p54326 : (c9660 a b) * TCGen.eval a b TCGen.B = (c6634 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c609 a b)) (p1843 a b)) (p1841 a b)) (p2093 a b)) (p2095 a b)) (p21918 a b)) (p27129 a b)) (p54320 a b)) (p54324 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c609 a b)) (p21795 a b)) (p41348 a b)) (p41351 a b)) rfl
theorem p54327 : (c6634 a b) * TCGen.eval a b TCGen.b = (c9660 a b) := tc_inv a b (p54326 a b)
theorem p54328 : (c4935 a b) * TCGen.eval a b TCGen.a = (c9661 a b) := rfl
theorem p54330 : (c9661 a b) * TCGen.eval a b TCGen.b = (c9662 a b) := rfl
theorem p54331 : (c9662 a b) * TCGen.eval a b TCGen.B = (c9661 a b) := tc_inv a b (p54330 a b)
theorem p54332 : (c9662 a b) * TCGen.eval a b TCGen.a = (c9663 a b) := rfl
theorem p54333 : (c9663 a b) * TCGen.eval a b TCGen.A = (c9662 a b) := tc_inv a b (p54332 a b)
theorem p54334 : (c9663 a b) * TCGen.eval a b TCGen.B = (c5408 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c609 a b)) (p1843 a b)) (p4583 a b)) (p22679 a b)) (p11441 a b)) (p3636 a b)) (p11388 a b)) (p11399 a b)) (p36386 a b)) (p54328 a b)) (p54330 a b)) (p54332 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c609 a b)) (p21795 a b)) (p21993 a b)) (p34201 a b)) (p36150 a b)) rfl
theorem p54335 : (c5408 a b) * TCGen.eval a b TCGen.b = (c9663 a b) := tc_inv a b (p54334 a b)
theorem p54336 : (c7309 a b) * TCGen.eval a b TCGen.b = (c9664 a b) := rfl
theorem p54337 : (c9664 a b) * TCGen.eval a b TCGen.B = (c7309 a b) := tc_inv a b (p54336 a b)
theorem p54338 : (c9664 a b) * TCGen.eval a b TCGen.A = (c8496 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c609 a b)) (p1843 a b)) (p4583 a b)) (p22705 a b)) (p11436 a b)) (p30120 a b)) (p3717 a b)) (p3715 a b)) (p31910 a b)) (p31841 a b)) (p54336 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c609 a b)) (p10322 a b)) (p19965 a b)) (p19967 a b)) (p44136 a b)) (p44063 a b)) rfl
theorem p54340 : (c9655 a b) * TCGen.eval a b TCGen.b = (c2870 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c610 a b)) (p2169 a b)) (p36417 a b)) (p51754 a b)) (p54308 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c610 a b)) (p4572 a b)) (p2167 a b)) (p19590 a b)) (p20706 a b)) (p28662 a b)) (p28690 a b)) (p9443 a b)) rfl
theorem p54341 : (c9655 a b) = (c6872 a b) := tc_col_i a b (p54340 a b) (p51791 a b) rfl
theorem p54342 : (c6872 a b) = (c9655 a b) := tc_sym (p54341 a b)
theorem p54343 : (c9655 a b) = (c6872 a b) := tc_sym (p54342 a b)
theorem p54344 : (c6872 a b) = (c9655 a b) := tc_sym (p54343 a b)
theorem p54345 : (c6873 a b) = (c9656 a b) := tc_col a b (p54344 a b) (p27602 a b) (p54310 a b)
theorem p54346 : (c9656 a b) = (c6873 a b) := tc_sym (p54345 a b)
theorem p54347 : (c6872 a b) = (c9655 a b) := tc_sym (p54343 a b)
theorem p54348 : (c6872 a b) * TCGen.eval a b TCGen.A = (c6875 a b) := tc_cong a b (p54347 a b) (p54309 a b) rfl
theorem p54349 : (c6875 a b) * TCGen.eval a b TCGen.a = (c6872 a b) := tc_inv a b (p54348 a b)
theorem p54350 : (c6873 a b) = (c9656 a b) := tc_sym (p54346 a b)
theorem p54351 : (c6873 a b) * TCGen.eval a b TCGen.b = (c9657 a b) := tc_cong a b (p54350 a b) (p54312 a b) rfl
theorem p54352 : (c9657 a b) * TCGen.eval a b TCGen.B = (c6873 a b) := tc_inv a b (p54351 a b)
theorem p54353 : (c6873 a b) = (c9656 a b) := tc_sym (p54346 a b)
theorem p54354 : (c6873 a b) * TCGen.eval a b TCGen.B = (c9658 a b) := tc_cong a b (p54353 a b) (p54316 a b) rfl
theorem p54355 : (c9658 a b) * TCGen.eval a b TCGen.b = (c6873 a b) := tc_inv a b (p54354 a b)
theorem p54356 : (c8322 a b) * TCGen.eval a b TCGen.a = (c9665 a b) := rfl
theorem p54357 : (c9665 a b) * TCGen.eval a b TCGen.A = (c8322 a b) := tc_inv a b (p54356 a b)
theorem p54358 : (c9665 a b) * TCGen.eval a b TCGen.B = (c9666 a b) := rfl
theorem p54359 : (c9666 a b) * TCGen.eval a b TCGen.b = (c9665 a b) := tc_inv a b (p54358 a b)
theorem p54360 : (c9666 a b) * TCGen.eval a b TCGen.a = (c3436 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c610 a b)) (p2169 a b)) (p36417 a b)) (p4372 a b)) (p36377 a b)) (p7307 a b)) (p51756 a b)) (p54356 a b)) (p54358 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c610 a b)) (p1859 a b)) (p1855 a b)) (p1977 a b)) (p1975 a b)) (p22794 a b)) (p11015 a b)) (p20165 a b)) rfl
theorem p54361 : (c3436 a b) * TCGen.eval a b TCGen.A = (c9666 a b) := tc_inv a b (p54360 a b)
theorem p54362 : (c8348 a b) * TCGen.eval a b TCGen.b = (c1800 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c612 a b)) (p1856 a b)) (p579 a b)) (p19590 a b)) (p3937 a b)) (p19573 a b)) (p28765 a b)) (p4348 a b)) (p36540 a b)) (p9668 a b)) (p16846 a b)) (p42856 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c612 a b)) (p1977 a b)) (p14105 a b)) (p5580 a b)) (p5578 a b)) rfl
theorem p54363 : (c8348 a b) = (c7536 a b) := tc_col_i a b (p54362 a b) (p35072 a b) rfl
theorem p54364 : (c7536 a b) = (c8348 a b) := tc_sym (p54363 a b)
theorem p54365 : (c8348 a b) = (c7536 a b) := tc_sym (p54364 a b)
theorem p54366 : (c7536 a b) = (c8348 a b) := tc_sym (p54365 a b)
theorem p54367 : (c7536 a b) * TCGen.eval a b TCGen.a = (c4934 a b) := tc_cong a b (p54366 a b) (p42857 a b) rfl
theorem p54368 : (c4934 a b) * TCGen.eval a b TCGen.A = (c7536 a b) := tc_inv a b (p54367 a b)
theorem p54369 : (c7536 a b) = (c8348 a b) := tc_sym (p54365 a b)
theorem p54370 : (c7545 a b) = (c9420 a b) := tc_col a b (p54369 a b) (p40665 a b) (p51870 a b)
theorem p54371 : (c9420 a b) = (c7545 a b) := tc_sym (p54370 a b)
theorem p54372 : (c7545 a b) = (c9420 a b) := tc_sym (p54371 a b)
theorem p54373 : (c7545 a b) * TCGen.eval a b TCGen.A = (c9419 a b) := tc_cong a b (p54372 a b) (p51868 a b) rfl
theorem p54374 : (c9419 a b) * TCGen.eval a b TCGen.a = (c7545 a b) := tc_inv a b (p54373 a b)
theorem p54375 : (c5491 a b) * TCGen.eval a b TCGen.b = (c3332 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c613 a b)) (p1862 a b)) (p1864 a b)) (p1866 a b)) (p21711 a b)) (p21710 a b)) (p53414 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c613 a b)) (p1862 a b)) (p2011 a b)) (p28360 a b)) (p28362 a b)) (p28363 a b)) (p3885 a b)) (p28380 a b)) (p25593 a b)) (p25592 a b)) rfl
theorem p54376 : (c3332 a b) * TCGen.eval a b TCGen.B = (c5491 a b) := tc_inv a b (p54375 a b)
theorem p54377 : (c9599 a b) * TCGen.eval a b TCGen.B = (c9667 a b) := rfl
theorem p54378 : (c9667 a b) * TCGen.eval a b TCGen.b = (c9599 a b) := tc_inv a b (p54377 a b)
theorem p54379 : (c9667 a b) * TCGen.eval a b TCGen.A = (c9668 a b) := rfl
theorem p54380 : (c9668 a b) * TCGen.eval a b TCGen.a = (c9667 a b) := tc_inv a b (p54379 a b)
theorem p54381 : (c9667 a b) * TCGen.eval a b TCGen.a = (c9338 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c613 a b)) (p1862 a b)) (p1864 a b)) (p2001 a b)) (p53401 a b)) (p53402 a b)) (p53710 a b)) (p54377 a b)) (p54379 a b)) (p54380 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c613 a b)) (p1862 a b)) (p2003 a b)) (p21807 a b)) (p53446 a b)) (p53445 a b)) (p51015 a b)) rfl
theorem p54382 : (c9338 a b) * TCGen.eval a b TCGen.A = (c9667 a b) := tc_inv a b (p54381 a b)
theorem p54383 : (c9338 a b) * TCGen.eval a b TCGen.a = (c9669 a b) := rfl
theorem p54385 : (c9669 a b) * TCGen.eval a b TCGen.b = (c7310 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c613 a b)) (p1862 a b)) (p2003 a b)) (p21807 a b)) (p51015 a b)) (p54383 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c613 a b)) (p1861 a b)) (p1735 a b)) (p2093 a b)) (p9903 a b)) (p9899 a b)) (p32259 a b)) (p5227 a b)) (p5225 a b)) (p5437 a b)) (p50284 a b)) rfl
theorem p54387 : (c4000 a b) * TCGen.eval a b TCGen.a = (c9670 a b) := rfl
theorem p54388 : (c9670 a b) * TCGen.eval a b TCGen.A = (c4000 a b) := tc_inv a b (p54387 a b)
theorem p54389 : (c9670 a b) * TCGen.eval a b TCGen.b = (c7096 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p53373 a b)) (p13386 a b)) (p21938 a b)) (p53404 a b)) (p50124 a b)) (p24820 a b)) (p54387 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p2011 a b)) (p28360 a b)) (p28362 a b)) rfl
theorem p54390 : (c7096 a b) * TCGen.eval a b TCGen.B = (c9670 a b) := tc_inv a b (p54389 a b)
theorem p54391 : (c9230 a b) * TCGen.eval a b TCGen.a = (c667 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p53373 a b)) (p13380 a b)) (p27188 a b)) (p42888 a b)) (p42917 a b)) (p21083 a b)) (p27226 a b)) (p50153 a b)) (p50155 a b)) (path_step a b (path_nil a b (c614 a b)) (p2003 a b)) rfl
theorem p54392 : (c9230 a b) = (c5581 a b) := tc_col_i a b (p54391 a b) (p21807 a b) rfl
theorem p54393 : (c5581 a b) = (c9230 a b) := tc_sym (p54392 a b)
theorem p54394 : (c9230 a b) = (c5581 a b) := tc_sym (p54393 a b)
theorem p54395 : (c5581 a b) = (c9230 a b) := tc_sym (p54394 a b)
theorem p54396 : (c3090 a b) = (c9229 a b) := tc_col a b (p54395 a b) (p53446 a b) (p50156 a b)
theorem p54397 : (c9229 a b) = (c3090 a b) := tc_sym (p54396 a b)
theorem p54398 : (c5581 a b) = (c9230 a b) := tc_sym (p54394 a b)
theorem p54399 : (c9338 a b) = (c9231 a b) := tc_col a b (p54398 a b) (p51015 a b) (p50157 a b)
theorem p54400 : (c9231 a b) = (c9338 a b) := tc_sym (p54399 a b)
theorem p54401 : (c9338 a b) = (c9231 a b) := tc_sym (p54400 a b)
theorem p54402 : (c3090 a b) = (c9229 a b) := tc_sym (p54397 a b)
theorem p54403 : (c3090 a b) * TCGen.eval a b TCGen.b = (c6743 a b) := tc_cong a b (p54402 a b) (p50154 a b) rfl
theorem p54404 : (c6743 a b) * TCGen.eval a b TCGen.B = (c3090 a b) := tc_inv a b (p54403 a b)
theorem p54405 : (c9231 a b) = (c9338 a b) := tc_sym (p54401 a b)
theorem p54406 : (c9232 a b) = (c9669 a b) := tc_col a b (p54405 a b) (p50159 a b) (p54383 a b)
theorem p54407 : (c9669 a b) = (c9232 a b) := tc_sym (p54406 a b)
theorem p54408 : (c9231 a b) = (c9338 a b) := tc_sym (p54401 a b)
theorem p54409 : (c9231 a b) * TCGen.eval a b TCGen.A = (c9667 a b) := tc_cong a b (p54408 a b) (p54382 a b) rfl
theorem p54410 : (c9667 a b) * TCGen.eval a b TCGen.a = (c9231 a b) := tc_inv a b (p54409 a b)
theorem p54411 : (c9231 a b) = (c9338 a b) := tc_sym (p54401 a b)
theorem p54412 : (c9231 a b) * TCGen.eval a b TCGen.b = (c9327 a b) := tc_cong a b (p54411 a b) (p51013 a b) rfl
theorem p54413 : (c9327 a b) * TCGen.eval a b TCGen.B = (c9231 a b) := tc_inv a b (p54412 a b)
theorem p54414 : (c9231 a b) = (c9338 a b) := tc_sym (p54401 a b)
theorem p54415 : (c9231 a b) * TCGen.eval a b TCGen.B = (c5581 a b) := tc_cong a b (p54414 a b) (p51014 a b) rfl
theorem p54416 : (c5581 a b) * TCGen.eval a b TCGen.b = (c9231 a b) := tc_inv a b (p54415 a b)
theorem p54417 : (c9232 a b) = (c9669 a b) := tc_sym (p54407 a b)
theorem p54418 : (c9232 a b) * TCGen.eval a b TCGen.b = (c7310 a b) := tc_cong a b (p54417 a b) (p54385 a b) rfl
theorem p54419 : (c7310 a b) * TCGen.eval a b TCGen.B = (c9232 a b) := tc_inv a b (p54418 a b)
theorem p54420 : (c5617 a b) * TCGen.eval a b TCGen.a = (c9671 a b) := rfl
theorem p54421 : (c9671 a b) * TCGen.eval a b TCGen.A = (c5617 a b) := tc_inv a b (p54420 a b)
theorem p54422 : (c9671 a b) * TCGen.eval a b TCGen.b = (c9581 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p53373 a b)) (p13386 a b)) (p21923 a b)) (p21922 a b)) (p21938 a b)) (p21940 a b)) (p21942 a b)) (p21943 a b)) (p54420 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p2001 a b)) (p53401 a b)) (p53783 a b)) (p53782 a b)) rfl
theorem p54423 : (c9581 a b) * TCGen.eval a b TCGen.B = (c9671 a b) := tc_inv a b (p54422 a b)
theorem p54424 : (c9361 a b) * TCGen.eval a b TCGen.a = (c6898 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p53373 a b)) (p13386 a b)) (p27109 a b)) (p43742 a b)) (p43744 a b)) (p10641 a b)) (p51121 a b)) (p51395 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p2011 a b)) (p14547 a b)) (p39679 a b)) (p53950 a b)) (p51797 a b)) (p27666 a b)) rfl
theorem p54425 : (c9361 a b) = (c3770 a b) := tc_col_i a b (p54424 a b) (p40048 a b) rfl
theorem p54426 : (c3770 a b) = (c9361 a b) := tc_sym (p54425 a b)
theorem p54427 : (c9361 a b) = (c3770 a b) := tc_sym (p54426 a b)
theorem p54428 : (c3770 a b) = (c9361 a b) := tc_sym (p54427 a b)
theorem p54429 : (c3770 a b) * TCGen.eval a b TCGen.A = (c9342 a b) := tc_cong a b (p54428 a b) (p51396 a b) rfl
theorem p54430 : (c9342 a b) * TCGen.eval a b TCGen.a = (c3770 a b) := tc_inv a b (p54429 a b)
theorem p54431 : (c3770 a b) = (c9361 a b) := tc_sym (p54427 a b)
theorem p54432 : (c3771 a b) = (c9365 a b) := tc_col a b (p54431 a b) (p12451 a b) (p51409 a b)
theorem p54433 : (c9365 a b) = (c3771 a b) := tc_sym (p54432 a b)
theorem p54434 : (c3771 a b) = (c9365 a b) := tc_sym (p54433 a b)
theorem p54435 : (c7407 a b) = (c9366 a b) := tc_col a b (p54434 a b) (p40059 a b) (p51411 a b)
theorem p54436 : (c9366 a b) = (c7407 a b) := tc_sym (p54435 a b)
theorem p54437 : (c7407 a b) = (c9366 a b) := tc_sym (p54436 a b)
theorem p54438 : (c9492 a b) = (c9367 a b) := tc_col a b (p54437 a b) (p52669 a b) (p51413 a b)
theorem p54439 : (c9367 a b) = (c9492 a b) := tc_sym (p54438 a b)
theorem p54440 : (c9492 a b) = (c9367 a b) := tc_sym (p54439 a b)
theorem p54441 : (c9367 a b) = (c9492 a b) := tc_sym (p54440 a b)
theorem p54442 : (c9368 a b) = (c8696 a b) := tc_col a b (p54441 a b) (p51415 a b) (p52671 a b)
theorem p54443 : (c8696 a b) = (c9368 a b) := tc_sym (p54442 a b)
theorem p54444 : (c9368 a b) = (c8696 a b) := tc_sym (p54443 a b)
theorem p54445 : (c9367 a b) = (c9492 a b) := tc_sym (p54440 a b)
theorem p54446 : (c9367 a b) * TCGen.eval a b TCGen.B = (c7407 a b) := tc_cong a b (p54445 a b) (p52670 a b) rfl
theorem p54448 : (c8696 a b) = (c9368 a b) := tc_sym (p54444 a b)
theorem p54449 : (c8696 a b) * TCGen.eval a b TCGen.A = (c9367 a b) := tc_cong a b (p54448 a b) (p51416 a b) rfl
theorem p54451 : (c8696 a b) = (c9368 a b) := tc_sym (p54444 a b)
theorem p54452 : (c8696 a b) * TCGen.eval a b TCGen.b = (c4939 a b) := tc_cong a b (p54451 a b) (p51417 a b) rfl
theorem p54453 : (c4939 a b) * TCGen.eval a b TCGen.B = (c8696 a b) := tc_inv a b (p54452 a b)
theorem p54454 : (c8464 a b) * TCGen.eval a b TCGen.A = (c2630 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p53373 a b)) (p13380 a b)) (p27196 a b)) (p27195 a b)) (p27188 a b)) (p43770 a b)) (p43776 a b)) (p43775 a b)) (p3445 a b)) (p43787 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p1866 a b)) (p21711 a b)) (p53428 a b)) rfl
theorem p54455 : (c8464 a b) = (c5548 a b) := tc_col_i a b (p54454 a b) (p53416 a b) rfl
theorem p54456 : (c5548 a b) = (c8464 a b) := tc_sym (p54455 a b)
theorem p54457 : (c8464 a b) = (c5548 a b) := tc_sym (p54456 a b)
theorem p54458 : (c5548 a b) = (c8464 a b) := tc_sym (p54457 a b)
theorem p54459 : (c5548 a b) * TCGen.eval a b TCGen.b = (c1170 a b) := tc_cong a b (p54458 a b) (p43788 a b) rfl
theorem p54460 : (c1170 a b) * TCGen.eval a b TCGen.B = (c5548 a b) := tc_inv a b (p54459 a b)
theorem p54461 : (c5548 a b) = (c8464 a b) := tc_sym (p54457 a b)
theorem p54462 : (c5548 a b) * TCGen.eval a b TCGen.B = (c878 a b) := tc_cong a b (p54461 a b) (p44228 a b) rfl
theorem p54463 : (c878 a b) * TCGen.eval a b TCGen.b = (c5548 a b) := tc_inv a b (p54462 a b)
theorem p54464 : (c5491 a b) * TCGen.eval a b TCGen.B = (c3918 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p1866 a b)) (p53414 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p2003 a b)) (p21807 a b)) (p50899 a b)) (p50780 a b)) (p50819 a b)) (p50830 a b)) (p50832 a b)) (p49932 a b)) (p39769 a b)) (p23411 a b)) (p5184 a b)) (p35590 a b)) rfl
theorem p54465 : (c3918 a b) * TCGen.eval a b TCGen.b = (c5491 a b) := tc_inv a b (p54464 a b)
theorem p54466 : (c4356 a b) * TCGen.eval a b TCGen.B = (c9312 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p1866 a b)) (p21711 a b)) (p54462 a b)) (p2567 a b)) (p2569 a b)) (p2350 a b)) (p44146 a b)) (p19956 a b)) (p14881 a b)) (p14883 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p2003 a b)) (p21815 a b)) (p21817 a b)) (p50762 a b)) rfl
theorem p54467 : (c9312 a b) * TCGen.eval a b TCGen.b = (c4356 a b) := tc_inv a b (p54466 a b)
theorem p54468 : (c9599 a b) * TCGen.eval a b TCGen.b = (c9672 a b) := rfl
theorem p54469 : (c9672 a b) * TCGen.eval a b TCGen.B = (c9599 a b) := tc_inv a b (p54468 a b)
theorem p54470 : (c9672 a b) * TCGen.eval a b TCGen.b = (c9673 a b) := rfl
theorem p54472 : (c9673 a b) * TCGen.eval a b TCGen.b = (c9667 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p1866 a b)) (p1868 a b)) (p2877 a b)) (p53710 a b)) (p54468 a b)) (p54470 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p2011 a b)) (p14547 a b)) (p2006 a b)) (p21807 a b)) (p50899 a b)) (p50984 a b)) (p54413 a b)) (p54409 a b)) rfl
theorem p54473 : (c9667 a b) * TCGen.eval a b TCGen.B = (c9673 a b) := tc_inv a b (p54472 a b)
theorem p54474 : (c3918 a b) * TCGen.eval a b TCGen.B = (c9674 a b) := rfl
theorem p54475 : (c9674 a b) * TCGen.eval a b TCGen.b = (c3918 a b) := tc_inv a b (p54474 a b)
theorem p54476 : (c9674 a b) * TCGen.eval a b TCGen.B = (c3338 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p1864 a b)) (p2001 a b)) (p2878 a b)) (p1869 a b)) (p53414 a b)) (p54464 a b)) (p54474 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c614 a b)) (p2003 a b)) (p2005 a b)) (p14546 a b)) (p28360 a b)) (p4015 a b)) (p3851 a b)) (p3853 a b)) (p28377 a b)) rfl
theorem p54481 : (c3332 a b) * TCGen.eval a b TCGen.b = (c9676 a b) := rfl
theorem p54482 : (c9676 a b) * TCGen.eval a b TCGen.B = (c3332 a b) := tc_inv a b (p54481 a b)
theorem p54484 : (c9358 a b) * TCGen.eval a b TCGen.b = (c7989 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p53373 a b)) (p13386 a b)) (p27109 a b)) (p43742 a b)) (p51236 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p2001 a b)) (p2878 a b)) (p53440 a b)) (p2889 a b)) (p15588 a b)) (p39757 a b)) rfl
theorem p54485 : (c7989 a b) * TCGen.eval a b TCGen.B = (c9358 a b) := tc_inv a b (p54484 a b)
theorem p54486 : (c9232 a b) * TCGen.eval a b TCGen.a = (c9668 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p53373 a b)) (p1987 a b)) (p1862 a b)) (p2003 a b)) (p21815 a b)) (p10105 a b)) (p53445 a b)) (p54416 a b)) (p50159 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p2001 a b)) (p53401 a b)) (p53783 a b)) (p53713 a b)) (p54377 a b)) (p54379 a b)) rfl
theorem p54487 : (c9668 a b) * TCGen.eval a b TCGen.A = (c9232 a b) := tc_inv a b (p54486 a b)
theorem p54488 : (c5616 a b) * TCGen.eval a b TCGen.B = (c4329 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p53373 a b)) (p13386 a b)) (p21938 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p1866 a b)) (p21711 a b)) (p54462 a b)) (p2566 a b)) (p44233 a b)) (p29177 a b)) (p44306 a b)) (p49989 a b)) (p31187 a b)) (p26946 a b)) (p26954 a b)) (p26931 a b)) rfl
theorem p54489 : (c4329 a b) * TCGen.eval a b TCGen.b = (c5616 a b) := tc_inv a b (p54488 a b)
theorem p54490 : (c1733 a b) * TCGen.eval a b TCGen.b = (c9668 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p53373 a b)) (p13386 a b)) (p21923 a b)) (p21919 a b)) (p30295 a b)) (p19843 a b)) (p48653 a b)) (p48658 a b)) (p52922 a b)) (p5387 a b)) (p5385 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p2001 a b)) (p53710 a b)) (p54377 a b)) (p54379 a b)) rfl
theorem p54491 : (c9668 a b) * TCGen.eval a b TCGen.B = (c1733 a b) := tc_inv a b (p54490 a b)
theorem p54492 : (c3924 a b) * TCGen.eval a b TCGen.b = (c5491 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p53373 a b)) (p13386 a b)) (p21923 a b)) (p27129 a b)) (p54320 a b)) (p54322 a b)) (p44155 a b)) (p14882 a b)) (p44148 a b)) (p30431 a b)) (p30343 a b)) (p5157 a b)) (p30349 a b)) (path_step a b (path_step a b (path_nil a b (c615 a b)) (p1866 a b)) (p53414 a b)) rfl
theorem p54493 : (c3924 a b) = (c3918 a b) := tc_col_i a b (p54492 a b) (p54464 a b) rfl
theorem p54494 : (c3918 a b) = (c3924 a b) := tc_sym (p54493 a b)
theorem p54495 : (c3924 a b) = (c3918 a b) := tc_sym (p54494 a b)
theorem p54496 : (c3918 a b) = (c3924 a b) := tc_sym (p54495 a b)
theorem p54497 : (c1672 a b) = (c1661 a b) := tc_col a b (p54496 a b) (p35591 a b) (p35588 a b)
theorem p54498 : (c1661 a b) = (c1672 a b) := tc_sym (p54497 a b)
theorem p54499 : (c1672 a b) = (c1661 a b) := tc_sym (p54498 a b)
theorem p54500 : (c3918 a b) = (c3924 a b) := tc_sym (p54495 a b)
theorem p54501 : (c1674 a b) = (c1663 a b) := tc_col a b (p54500 a b) (p30341 a b) (p30350 a b)
theorem p54502 : (c1663 a b) = (c1674 a b) := tc_sym (p54501 a b)
theorem p54503 : (c1674 a b) = (c1663 a b) := tc_sym (p54502 a b)
theorem p54504 : (c3918 a b) = (c3924 a b) := tc_sym (p54495 a b)
theorem p54505 : (c9674 a b) = (c9379 a b) := tc_col a b (p54504 a b) (p54474 a b) (p51487 a b)
theorem p54506 : (c9379 a b) = (c9674 a b) := tc_sym (p54505 a b)
theorem p54507 : (c9674 a b) = (c9379 a b) := tc_sym (p54506 a b)
theorem p54511 : (c1661 a b) = (c1672 a b) := tc_sym (p54499 a b)
theorem p54512 : (c1661 a b) * TCGen.eval a b TCGen.A = (c3918 a b) := tc_cong a b (p54511 a b) (p35590 a b) rfl
theorem p54513 : (c3918 a b) * TCGen.eval a b TCGen.a = (c1661 a b) := tc_inv a b (p54512 a b)
theorem p54514 : (c1661 a b) = (c1672 a b) := tc_sym (p54499 a b)
theorem p54515 : (c1661 a b) * TCGen.eval a b TCGen.b = (c1671 a b) := tc_cong a b (p54514 a b) (p5185 a b) rfl
theorem p54516 : (c1671 a b) * TCGen.eval a b TCGen.B = (c1661 a b) := tc_inv a b (p54515 a b)
theorem p54517 : (c1663 a b) = (c1674 a b) := tc_sym (p54503 a b)
theorem p54518 : (c1663 a b) * TCGen.eval a b TCGen.a = (c3918 a b) := tc_cong a b (p54517 a b) (p30340 a b) rfl
theorem p54519 : (c3918 a b) * TCGen.eval a b TCGen.A = (c1663 a b) := tc_inv a b (p54518 a b)
theorem p54520 : (c1663 a b) = (c1674 a b) := tc_sym (p54503 a b)
theorem p54521 : (c1663 a b) * TCGen.eval a b TCGen.B = (c1675 a b) := tc_cong a b (p54520 a b) (p5190 a b) rfl
theorem p54522 : (c1675 a b) * TCGen.eval a b TCGen.b = (c1663 a b) := tc_inv a b (p54521 a b)
theorem p54523 : (c9379 a b) = (c9674 a b) := tc_sym (p54507 a b)
theorem p54524 : (c9379 a b) * TCGen.eval a b TCGen.b = (c3918 a b) := tc_cong a b (p54523 a b) (p54475 a b) rfl
theorem p54525 : (c3918 a b) * TCGen.eval a b TCGen.B = (c9379 a b) := tc_inv a b (p54524 a b)
theorem p54526 : (c9379 a b) = (c9674 a b) := tc_sym (p54507 a b)
theorem p54527 : (c9379 a b) * TCGen.eval a b TCGen.B = (c3338 a b) := tc_cong a b (p54526 a b) (p54476 a b) rfl
theorem p54528 : (c3338 a b) * TCGen.eval a b TCGen.b = (c9379 a b) := tc_inv a b (p54527 a b)
theorem p54529 : (c9671 a b) * TCGen.eval a b TCGen.B = (c9677 a b) := rfl
theorem p54530 : (c9677 a b) * TCGen.eval a b TCGen.b = (c9671 a b) := tc_inv a b (p54529 a b)
theorem p54531 : (c9677 a b) * TCGen.eval a b TCGen.B = (c9678 a b) := rfl
theorem p54532 : (c9678 a b) * TCGen.eval a b TCGen.b = (c9677 a b) := tc_inv a b (p54531 a b)
theorem p54533 : (c9678 a b) * TCGen.eval a b TCGen.B = (c9581 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p53373 a b)) (p13380 a b)) (p13378 a b)) (p27110 a b)) (p21938 a b)) (p54488 a b)) (p46322 a b)) (p52161 a b)) (p54420 a b)) (p54529 a b)) (p54531 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c615 a b)) (p1866 a b)) (p1868 a b)) (p2877 a b)) (p53401 a b)) rfl
theorem p54534 : (c9581 a b) * TCGen.eval a b TCGen.b = (c9678 a b) := tc_inv a b (p54533 a b)
theorem p54535 : (c9671 a b) * TCGen.eval a b TCGen.a = (c9679 a b) := rfl
theorem p54536 : (c9679 a b) * TCGen.eval a b TCGen.A = (c9671 a b) := tc_inv a b (p54535 a b)
theorem p54538 : (c9676 a b) * TCGen.eval a b TCGen.A = (c9378 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p53414 a b)) (p54375 a b)) (p25593 a b)) (p25592 a b)) (p54481 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p53414 a b)) (p54464 a b)) (p54519 a b)) (p54518 a b)) (p54525 a b)) (p51485 a b)) rfl
theorem p54539 : (c9676 a b) = (c9379 a b) := tc_col_i a b (p54538 a b) (p51484 a b) rfl
theorem p54540 : (c9379 a b) = (c9676 a b) := tc_sym (p54539 a b)
theorem p54541 : (c9676 a b) = (c9379 a b) := tc_sym (p54540 a b)
theorem p54542 : (c9379 a b) = (c9676 a b) := tc_sym (p54541 a b)
theorem p54543 : (c3338 a b) = (c3332 a b) := tc_col a b (p54542 a b) (p54527 a b) (p54482 a b)
theorem p54544 : (c3332 a b) = (c3338 a b) := tc_sym (p54543 a b)
theorem p54545 : (c3338 a b) = (c3332 a b) := tc_sym (p54544 a b)
theorem p54546 : (c3332 a b) = (c3338 a b) := tc_sym (p54545 a b)
theorem p54547 : (c1298 a b) = (c1288 a b) := tc_col a b (p54546 a b) (p28381 a b) (p28378 a b)
theorem p54548 : (c1288 a b) = (c1298 a b) := tc_sym (p54547 a b)
theorem p54549 : (c1298 a b) = (c1288 a b) := tc_sym (p54548 a b)
theorem p54550 : (c3332 a b) = (c3338 a b) := tc_sym (p54545 a b)
theorem p54551 : (c1300 a b) = (c1290 a b) := tc_col a b (p54550 a b) (p25593 a b) (p25596 a b)
theorem p54552 : (c1290 a b) = (c1300 a b) := tc_sym (p54551 a b)
theorem p54553 : (c1300 a b) = (c1290 a b) := tc_sym (p54552 a b)
theorem p54554 : (c3332 a b) = (c3338 a b) := tc_sym (p54545 a b)
theorem p54555 : (c3332 a b) * TCGen.eval a b TCGen.b = (c9379 a b) := tc_cong a b (p54554 a b) (p54528 a b) rfl
theorem p54556 : (c9379 a b) * TCGen.eval a b TCGen.B = (c3332 a b) := tc_inv a b (p54555 a b)
theorem p54557 : (c1288 a b) = (c1298 a b) := tc_sym (p54549 a b)
theorem p54558 : (c1289 a b) = (c1299 a b) := tc_col a b (p54557 a b) (p3855 a b) (p3887 a b)
theorem p54559 : (c1299 a b) = (c1289 a b) := tc_sym (p54558 a b)
theorem p54560 : (c1288 a b) = (c1298 a b) := tc_sym (p54549 a b)
theorem p54561 : (c1288 a b) * TCGen.eval a b TCGen.A = (c3332 a b) := tc_cong a b (p54560 a b) (p28380 a b) rfl
theorem p54562 : (c3332 a b) * TCGen.eval a b TCGen.a = (c1288 a b) := tc_inv a b (p54561 a b)
theorem p54563 : (c1288 a b) = (c1298 a b) := tc_sym (p54549 a b)
theorem p54564 : (c1288 a b) * TCGen.eval a b TCGen.b = (c1297 a b) := tc_cong a b (p54563 a b) (p3886 a b) rfl
theorem p54565 : (c1297 a b) * TCGen.eval a b TCGen.B = (c1288 a b) := tc_inv a b (p54564 a b)
theorem p54569 : (c1290 a b) = (c1300 a b) := tc_sym (p54553 a b)
theorem p54570 : (c1290 a b) * TCGen.eval a b TCGen.a = (c3332 a b) := tc_cong a b (p54569 a b) (p25592 a b) rfl
theorem p54571 : (c3332 a b) * TCGen.eval a b TCGen.A = (c1290 a b) := tc_inv a b (p54570 a b)
theorem p54572 : (c1290 a b) = (c1300 a b) := tc_sym (p54553 a b)
theorem p54573 : (c1290 a b) * TCGen.eval a b TCGen.B = (c1301 a b) := tc_cong a b (p54572 a b) (p3891 a b) rfl
theorem p54574 : (c1301 a b) * TCGen.eval a b TCGen.b = (c1290 a b) := tc_inv a b (p54573 a b)
theorem p54575 : (c1289 a b) = (c1299 a b) := tc_sym (p54559 a b)
theorem p54576 : (c1289 a b) * TCGen.eval a b TCGen.B = (c9584 a b) := tc_cong a b (p54575 a b) (p53559 a b) rfl
theorem p54577 : (c9584 a b) * TCGen.eval a b TCGen.b = (c1289 a b) := tc_inv a b (p54576 a b)
theorem p54578 : (c9379 a b) * TCGen.eval a b TCGen.a = (c9680 a b) := rfl
theorem p54579 : (c9680 a b) * TCGen.eval a b TCGen.A = (c9379 a b) := tc_inv a b (p54578 a b)
theorem p54580 : (c9680 a b) * TCGen.eval a b TCGen.b = (c9681 a b) := rfl
theorem p54581 : (c9681 a b) * TCGen.eval a b TCGen.B = (c9680 a b) := tc_inv a b (p54580 a b)
theorem p54582 : (c9681 a b) * TCGen.eval a b TCGen.b = (c9682 a b) := rfl
theorem p54584 : (c9682 a b) * TCGen.eval a b TCGen.a = (c9677 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p53414 a b)) (p54375 a b)) (p54555 a b)) (p54578 a b)) (p54580 a b)) (p54582 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p1867 a b)) (p2001 a b)) (p53401 a b)) (p54423 a b)) (p54529 a b)) rfl
theorem p54590 : (c3068 a b) * TCGen.eval a b TCGen.a = (c1675 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p53414 a b)) (p21448 a b)) (p9862 a b)) (p8628 a b)) (p8627 a b)) (p53472 a b)) (p10043 a b)) (p46609 a b)) (p46608 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p53414 a b)) (p54464 a b)) (p54519 a b)) (p5155 a b)) (p5154 a b)) (p54521 a b)) rfl
theorem p54591 : (c3068 a b) = (c7145 a b) := tc_col_i a b (p54590 a b) (p30366 a b) rfl
theorem p54592 : (c7145 a b) = (c3068 a b) := tc_sym (p54591 a b)
theorem p54593 : (c3068 a b) = (c7145 a b) := tc_sym (p54592 a b)
theorem p54594 : (c3068 a b) * TCGen.eval a b TCGen.a = (c1675 a b) := tc_cong a b (p54593 a b) (p30365 a b) rfl
theorem p54595 : (c1675 a b) * TCGen.eval a b TCGen.A = (c3068 a b) := tc_inv a b (p54594 a b)
theorem p54596 : (c3068 a b) = (c7145 a b) := tc_sym (p54592 a b)
theorem p54597 : (c8810 a b) = (c7144 a b) := tc_col a b (p54596 a b) (p46609 a b) (p30364 a b)
theorem p54598 : (c7144 a b) = (c8810 a b) := tc_sym (p54597 a b)
theorem p54599 : (c8810 a b) = (c7144 a b) := tc_sym (p54598 a b)
theorem p54600 : (c7144 a b) = (c8810 a b) := tc_sym (p54599 a b)
theorem p54601 : (c7144 a b) * TCGen.eval a b TCGen.a = (c3068 a b) := tc_cong a b (p54600 a b) (p46608 a b) rfl
theorem p54602 : (c3068 a b) * TCGen.eval a b TCGen.A = (c7144 a b) := tc_inv a b (p54601 a b)
theorem p54603 : (c7144 a b) = (c8810 a b) := tc_sym (p54599 a b)
theorem p54604 : (c3032 a b) = (c8809 a b) := tc_col a b (p54603 a b) (p38943 a b) (p46607 a b)
theorem p54605 : (c8809 a b) = (c3032 a b) := tc_sym (p54604 a b)
theorem p54606 : (c3032 a b) = (c8809 a b) := tc_sym (p54605 a b)
theorem p54607 : (c3687 a b) = (c8808 a b) := tc_col a b (p54606 a b) (p52367 a b) (p46605 a b)
theorem p54608 : (c8808 a b) = (c3687 a b) := tc_sym (p54607 a b)
theorem p54609 : (c3687 a b) = (c8808 a b) := tc_sym (p54608 a b)
theorem p54610 : (c3686 a b) = (c8807 a b) := tc_col a b (p54609 a b) (p12233 a b) (p46603 a b)
theorem p54611 : (c8807 a b) = (c3686 a b) := tc_sym (p54610 a b)
theorem p54612 : (c3686 a b) = (c8807 a b) := tc_sym (p54611 a b)
theorem p54613 : (c1617 a b) = (c8806 a b) := tc_col a b (p54612 a b) (p47766 a b) (p46601 a b)
theorem p54614 : (c8806 a b) = (c1617 a b) := tc_sym (p54613 a b)
theorem p54615 : (c1617 a b) = (c8806 a b) := tc_sym (p54614 a b)
theorem p54616 : (c8991 a b) = (c8805 a b) := tc_col a b (p54615 a b) (p47893 a b) (p46599 a b)
theorem p54617 : (c8805 a b) = (c8991 a b) := tc_sym (p54616 a b)
theorem p54618 : (c8991 a b) = (c8805 a b) := tc_sym (p54617 a b)
theorem p54619 : (c8805 a b) = (c8991 a b) := tc_sym (p54618 a b)
theorem p54620 : (c8805 a b) * TCGen.eval a b TCGen.b = (c1822 a b) := tc_cong a b (p54619 a b) (p47895 a b) rfl
theorem p54621 : (c1822 a b) * TCGen.eval a b TCGen.B = (c8805 a b) := tc_inv a b (p54620 a b)
theorem p54622 : (c8805 a b) = (c8991 a b) := tc_sym (p54618 a b)
theorem p54623 : (c8805 a b) * TCGen.eval a b TCGen.B = (c1617 a b) := tc_cong a b (p54622 a b) (p47894 a b) rfl
theorem p54624 : (c1617 a b) * TCGen.eval a b TCGen.b = (c8805 a b) := tc_inv a b (p54623 a b)
theorem p54625 : (c2620 a b) * TCGen.eval a b TCGen.a = (c9684 a b) := rfl
theorem p54626 : (c9684 a b) * TCGen.eval a b TCGen.A = (c2620 a b) := tc_inv a b (p54625 a b)
theorem p54627 : (c9684 a b) * TCGen.eval a b TCGen.a = (c9685 a b) := rfl
theorem p54628 : (c9685 a b) * TCGen.eval a b TCGen.A = (c9684 a b) := tc_inv a b (p54627 a b)
theorem p54629 : (c9685 a b) * TCGen.eval a b TCGen.b = (c9686 a b) := rfl
theorem p54631 : (c9686 a b) * TCGen.eval a b TCGen.b = (c9687 a b) := rfl
theorem p54633 : (c9687 a b) * TCGen.eval a b TCGen.a = (c9688 a b) := rfl
theorem p54635 : (c9688 a b) * TCGen.eval a b TCGen.a = (c6210 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p53414 a b)) (p21448 a b)) (p9862 a b)) (p8629 a b)) (p54625 a b)) (p54627 a b)) (p54629 a b)) (p54631 a b)) (p54633 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p1867 a b)) (p2001 a b)) (p53401 a b)) (p53783 a b)) (p24678 a b)) (p53631 a b)) rfl
theorem p54636 : (c6210 a b) * TCGen.eval a b TCGen.A = (c9688 a b) := tc_inv a b (p54635 a b)
theorem p54637 : (c9685 a b) * TCGen.eval a b TCGen.B = (c4482 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p53414 a b)) (p21448 a b)) (p8952 a b)) (p8632 a b)) (p54625 a b)) (p54627 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p1868 a b)) (p2877 a b)) (p53401 a b)) (p53783 a b)) (p24677 a b)) (p48316 a b)) (p48312 a b)) (p46296 a b)) (p15287 a b)) rfl
theorem p54638 : (c9685 a b) = (c6339 a b) := tc_col_i a b (p54637 a b) (p49316 a b) rfl
theorem p54639 : (c6339 a b) = (c9685 a b) := tc_sym (p54638 a b)
theorem p54640 : (c9685 a b) = (c6339 a b) := tc_sym (p54639 a b)
theorem p54641 : (c6339 a b) = (c9685 a b) := tc_sym (p54640 a b)
theorem p54642 : (c6339 a b) * TCGen.eval a b TCGen.A = (c9684 a b) := tc_cong a b (p54641 a b) (p54628 a b) rfl
theorem p54644 : (c6339 a b) = (c9685 a b) := tc_sym (p54640 a b)
theorem p54645 : (c6334 a b) = (c9686 a b) := tc_col a b (p54644 a b) (p53640 a b) (p54629 a b)
theorem p54646 : (c9686 a b) = (c6334 a b) := tc_sym (p54645 a b)
theorem p54647 : (c6334 a b) = (c9686 a b) := tc_sym (p54646 a b)
theorem p54648 : (c6335 a b) = (c9687 a b) := tc_col a b (p54647 a b) (p25099 a b) (p54631 a b)
theorem p54649 : (c9687 a b) = (c6335 a b) := tc_sym (p54648 a b)
theorem p54650 : (c6335 a b) = (c9687 a b) := tc_sym (p54649 a b)
theorem p54651 : (c6335 a b) * TCGen.eval a b TCGen.a = (c9688 a b) := tc_cong a b (p54650 a b) (p54633 a b) rfl
theorem p54652 : (c9688 a b) * TCGen.eval a b TCGen.A = (c6335 a b) := tc_inv a b (p54651 a b)
theorem p54653 : (c7192 a b) * TCGen.eval a b TCGen.b = (c6879 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p53414 a b)) (p54375 a b)) (p54571 a b)) (p3859 a b)) (p30502 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c616 a b)) (p1867 a b)) (p53373 a b)) (p13380 a b)) (p27196 a b)) (p21329 a b)) (p29477 a b)) (p36756 a b)) (p36752 a b)) (p42837 a b)) (p27618 a b)) rfl
theorem p54654 : (c6879 a b) * TCGen.eval a b TCGen.B = (c7192 a b) := tc_inv a b (p54653 a b)
theorem p54655 : (c5572 a b) * TCGen.eval a b TCGen.B = (c9689 a b) := rfl
theorem p54657 : (c9689 a b) * TCGen.eval a b TCGen.a = (c9678 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c617 a b)) (p1870 a b)) (p11231 a b)) (p21777 a b)) (p54655 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c617 a b)) (p2877 a b)) (p53401 a b)) (p54534 a b)) rfl
theorem p54659 : (c6733 a b) * TCGen.eval a b TCGen.B = (c9599 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c617 a b)) (p1870 a b)) (p1872 a b)) (p2869 a b)) (p2889 a b)) (p29105 a b)) (p29131 a b)) (p53493 a b)) (p21768 a b)) (p21766 a b)) (p28668 a b)) (p27200 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c617 a b)) (p2877 a b)) (p53401 a b)) (p53783 a b)) (p53713 a b)) rfl
theorem p54660 : (c6733 a b) = (c9672 a b) := tc_col_i a b (p54659 a b) (p54468 a b) rfl
theorem p54661 : (c9672 a b) = (c6733 a b) := tc_sym (p54660 a b)
theorem p54662 : (c6733 a b) = (c9672 a b) := tc_sym (p54661 a b)
theorem p54663 : (c6733 a b) * TCGen.eval a b TCGen.b = (c9673 a b) := tc_cong a b (p54662 a b) (p54470 a b) rfl
theorem p54664 : (c9673 a b) * TCGen.eval a b TCGen.B = (c6733 a b) := tc_inv a b (p54663 a b)
theorem p54665 : (c6733 a b) = (c9672 a b) := tc_sym (p54661 a b)
theorem p54666 : (c6733 a b) * TCGen.eval a b TCGen.B = (c9599 a b) := tc_cong a b (p54665 a b) (p54469 a b) rfl
theorem p54667 : (c9599 a b) * TCGen.eval a b TCGen.b = (c6733 a b) := tc_inv a b (p54666 a b)
theorem p54668 : (c4908 a b) * TCGen.eval a b TCGen.a = (c7115 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c617 a b)) (p1870 a b)) (p11237 a b)) (p51900 a b)) (p42709 a b)) (p48610 a b)) (p52329 a b)) (p52345 a b)) (p52347 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c617 a b)) (p1869 a b)) (p53414 a b)) (p54464 a b)) (p54519 a b)) (p54521 a b)) (p30321 a b)) (p28442 a b)) rfl
theorem p54669 : (c7115 a b) * TCGen.eval a b TCGen.A = (c4908 a b) := tc_inv a b (p54668 a b)
theorem p54670 : (c8333 a b) * TCGen.eval a b TCGen.B = (c9690 a b) := rfl
theorem p54671 : (c9690 a b) * TCGen.eval a b TCGen.b = (c8333 a b) := tc_inv a b (p54670 a b)
theorem p54672 : (c9690 a b) * TCGen.eval a b TCGen.a = (c9691 a b) := rfl
theorem p54673 : (c9691 a b) * TCGen.eval a b TCGen.A = (c9690 a b) := tc_inv a b (p54672 a b)
theorem p54674 : (c9691 a b) * TCGen.eval a b TCGen.b = (c9692 a b) := rfl
theorem p54675 : (c9692 a b) * TCGen.eval a b TCGen.B = (c9691 a b) := tc_inv a b (p54674 a b)
theorem p54676 : (c9692 a b) * TCGen.eval a b TCGen.A = (c9693 a b) := rfl
theorem p54677 : (c9693 a b) * TCGen.eval a b TCGen.a = (c9692 a b) := tc_inv a b (p54676 a b)
theorem p54678 : (c9693 a b) * TCGen.eval a b TCGen.B = (c9694 a b) := rfl
theorem p54680 : (c9694 a b) * TCGen.eval a b TCGen.a = (c9695 a b) := rfl
theorem p54682 : (c9695 a b) * TCGen.eval a b TCGen.b = (c9696 a b) := rfl
theorem p54684 : (c9696 a b) * TCGen.eval a b TCGen.A = (c9697 a b) := rfl
theorem p54686 : (c9697 a b) * TCGen.eval a b TCGen.B = (c9668 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c617 a b)) (p1870 a b)) (p11237 a b)) (p51900 a b)) (p54670 a b)) (p54672 a b)) (p54674 a b)) (p54676 a b)) (p54678 a b)) (p54680 a b)) (p54682 a b)) (p54684 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c617 a b)) (p2877 a b)) (p53710 a b)) (p54377 a b)) (p54379 a b)) rfl
theorem p54694 : (c9678 a b) * TCGen.eval a b TCGen.a = (c9700 a b) := rfl
theorem p54695 : (c9700 a b) * TCGen.eval a b TCGen.A = (c9678 a b) := tc_inv a b (p54694 a b)
theorem p54697 : (c7987 a b) * TCGen.eval a b TCGen.b = (c9701 a b) := rfl
theorem p54698 : (c9701 a b) * TCGen.eval a b TCGen.B = (c7987 a b) := tc_inv a b (p54697 a b)
theorem p54699 : (c9701 a b) * TCGen.eval a b TCGen.a = (c9702 a b) := rfl
theorem p54701 : (c9702 a b) * TCGen.eval a b TCGen.a = (c9703 a b) := rfl
theorem p54702 : (c9703 a b) * TCGen.eval a b TCGen.A = (c9702 a b) := tc_inv a b (p54701 a b)
theorem p54703 : (c9703 a b) * TCGen.eval a b TCGen.b = (c2732 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p1872 a b)) (p2869 a b)) (p2879 a b)) (p39763 a b)) (p48794 a b)) (p54697 a b)) (p54699 a b)) (p54701 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p11231 a b)) (p21675 a b)) (p9057 a b)) rfl
theorem p54705 : (c9700 a b) * TCGen.eval a b TCGen.a = (c9704 a b) := rfl
theorem p54706 : (c9704 a b) * TCGen.eval a b TCGen.A = (c9700 a b) := tc_inv a b (p54705 a b)
theorem p54707 : (c9704 a b) * TCGen.eval a b TCGen.a = (c9689 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p1872 a b)) (p2869 a b)) (p53439 a b)) (p2877 a b)) (p53710 a b)) (p53712 a b)) (p53782 a b)) (p54534 a b)) (p54694 a b)) (p54705 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p11231 a b)) (p21675 a b)) (p9057 a b)) (p53490 a b)) (p54655 a b)) rfl
theorem p54708 : (c9689 a b) * TCGen.eval a b TCGen.A = (c9704 a b) := tc_inv a b (p54707 a b)
theorem p54709 : (c9436 a b) * TCGen.eval a b TCGen.a = (c5020 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p1872 a b)) (p2869 a b)) (p2879 a b)) (p2881 a b)) (p2883 a b)) (p20612 a b)) (p20614 a b)) (p52150 a b)) (p52152 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p11231 a b)) (p11229 a b)) (p11227 a b)) (p30948 a b)) (p51586 a b)) (p40788 a b)) rfl
theorem p54710 : (c9436 a b) = (c9552 a b) := tc_col_i a b (p54709 a b) (p53115 a b) rfl
theorem p54711 : (c9552 a b) = (c9436 a b) := tc_sym (p54710 a b)
theorem p54712 : (c9436 a b) = (c9552 a b) := tc_sym (p54711 a b)
theorem p54713 : (c9436 a b) * TCGen.eval a b TCGen.a = (c5020 a b) := tc_cong a b (p54712 a b) (p53114 a b) rfl
theorem p54714 : (c5020 a b) * TCGen.eval a b TCGen.A = (c9436 a b) := tc_inv a b (p54713 a b)
theorem p54718 : (c9436 a b) = (c9552 a b) := tc_sym (p54711 a b)
theorem p54719 : (c9437 a b) = (c9562 a b) := tc_col a b (p54718 a b) (p52154 a b) (p53289 a b)
theorem p54720 : (c9562 a b) = (c9437 a b) := tc_sym (p54719 a b)
theorem p54721 : (c9436 a b) = (c9552 a b) := tc_sym (p54711 a b)
theorem p54722 : (c9436 a b) * TCGen.eval a b TCGen.B = (c8706 a b) := tc_cong a b (p54721 a b) (p53169 a b) rfl
theorem p54723 : (c8706 a b) * TCGen.eval a b TCGen.b = (c9436 a b) := tc_inv a b (p54722 a b)
theorem p54724 : (c9437 a b) = (c9562 a b) := tc_sym (p54720 a b)
theorem p54725 : (c9437 a b) * TCGen.eval a b TCGen.b = (c978 a b) := tc_cong a b (p54724 a b) (p53257 a b) rfl
theorem p54726 : (c978 a b) * TCGen.eval a b TCGen.B = (c9437 a b) := tc_inv a b (p54725 a b)
theorem p54727 : (c5918 a b) * TCGen.eval a b TCGen.B = (c9435 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p1872 a b)) (p2869 a b)) (p2889 a b)) (p15588 a b)) (p2883 a b)) (p20612 a b)) (p35063 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p11237 a b)) (p26012 a b)) (p11227 a b)) (p30948 a b)) (p53279 a b)) (p17109 a b)) (p54714 a b)) (p52153 a b)) rfl
theorem p54729 : (c7172 a b) * TCGen.eval a b TCGen.a = (c9690 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p1872 a b)) (p1874 a b)) (p2646 a b)) (p2761 a b)) (p2765 a b)) (p5849 a b)) (p25712 a b)) (p11787 a b)) (p32581 a b)) (p32583 a b)) (p30453 a b)) (p30451 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p11237 a b)) (p51900 a b)) (p54670 a b)) rfl
theorem p54730 : (c9690 a b) * TCGen.eval a b TCGen.A = (c7172 a b) := tc_inv a b (p54729 a b)
theorem p54731 : (c4263 a b) * TCGen.eval a b TCGen.A = (c3484 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p1872 a b)) (p1874 a b)) (p362 a b)) (p3219 a b)) (p3217 a b)) (p8852 a b)) (p8848 a b)) (p35394 a b)) (p35383 a b)) (p5695 a b)) (p10634 a b)) (p10632 a b)) (p19991 a b)) (p14639 a b)) (path_step a b (path_nil a b (c618 a b)) (p11231 a b)) rfl
theorem p54732 : (c4263 a b) = (c5572 a b) := tc_col_i a b (p54731 a b) (p21777 a b) rfl
theorem p54733 : (c5572 a b) = (c4263 a b) := tc_sym (p54732 a b)
theorem p54734 : (c4263 a b) = (c5572 a b) := tc_sym (p54733 a b)
theorem p54735 : (c4263 a b) * TCGen.eval a b TCGen.a = (c2732 a b) := tc_cong a b (p54734 a b) (p53489 a b) rfl
theorem p54736 : (c2732 a b) * TCGen.eval a b TCGen.A = (c4263 a b) := tc_inv a b (p54735 a b)
theorem p54737 : (c4263 a b) = (c5572 a b) := tc_sym (p54733 a b)
theorem p54738 : (c4263 a b) * TCGen.eval a b TCGen.A = (c3484 a b) := tc_cong a b (p54737 a b) (p21778 a b) rfl
theorem p54739 : (c3484 a b) * TCGen.eval a b TCGen.a = (c4263 a b) := tc_inv a b (p54738 a b)
theorem p54743 : (c4263 a b) = (c5572 a b) := tc_sym (p54733 a b)
theorem p54744 : (c4262 a b) = (c9689 a b) := tc_col a b (p54743 a b) (p14640 a b) (p54655 a b)
theorem p54745 : (c9689 a b) = (c4262 a b) := tc_sym (p54744 a b)
theorem p54749 : (c4262 a b) = (c9689 a b) := tc_sym (p54745 a b)
theorem p54750 : (c4262 a b) * TCGen.eval a b TCGen.a = (c9678 a b) := tc_cong a b (p54749 a b) (p54657 a b) rfl
theorem p54751 : (c9678 a b) * TCGen.eval a b TCGen.A = (c4262 a b) := tc_inv a b (p54750 a b)
theorem p54752 : (c4262 a b) = (c9689 a b) := tc_sym (p54745 a b)
theorem p54753 : (c3274 a b) = (c9704 a b) := tc_col a b (p54752 a b) (p19992 a b) (p54708 a b)
theorem p54754 : (c9704 a b) = (c3274 a b) := tc_sym (p54753 a b)
theorem p54755 : (c3274 a b) = (c9704 a b) := tc_sym (p54754 a b)
theorem p54756 : (c3273 a b) = (c9700 a b) := tc_col a b (p54755 a b) (p10630 a b) (p54706 a b)
theorem p54757 : (c9700 a b) = (c3273 a b) := tc_sym (p54756 a b)
theorem p54758 : (c3273 a b) = (c9700 a b) := tc_sym (p54757 a b)
theorem p54759 : (c4311 a b) = (c9678 a b) := tc_col a b (p54758 a b) (p19985 a b) (p54695 a b)
theorem p54760 : (c9678 a b) = (c4311 a b) := tc_sym (p54759 a b)
theorem p54761 : (c4311 a b) = (c9678 a b) := tc_sym (p54760 a b)
theorem p54762 : (c9579 a b) = (c4262 a b) := tc_col a b (p54761 a b) (p53352 a b) (p54751 a b)
theorem p54763 : (c4262 a b) = (c9579 a b) := tc_sym (p54762 a b)
theorem p54764 : (c9579 a b) = (c4262 a b) := tc_sym (p54763 a b)
theorem p54765 : (c4311 a b) = (c9678 a b) := tc_sym (p54760 a b)
theorem p54766 : (c4311 a b) * TCGen.eval a b TCGen.b = (c9677 a b) := tc_cong a b (p54765 a b) (p54532 a b) rfl
theorem p54767 : (c9677 a b) * TCGen.eval a b TCGen.B = (c4311 a b) := tc_inv a b (p54766 a b)
theorem p54768 : (c4311 a b) = (c9678 a b) := tc_sym (p54760 a b)
theorem p54769 : (c4311 a b) * TCGen.eval a b TCGen.B = (c9581 a b) := tc_cong a b (p54768 a b) (p54533 a b) rfl
theorem p54770 : (c9581 a b) * TCGen.eval a b TCGen.b = (c4311 a b) := tc_inv a b (p54769 a b)
theorem p54771 : (c4262 a b) = (c9579 a b) := tc_sym (p54764 a b)
theorem p54772 : (c4262 a b) * TCGen.eval a b TCGen.a = (c4311 a b) := tc_cong a b (p54771 a b) (p53351 a b) rfl
theorem p54773 : (c4311 a b) * TCGen.eval a b TCGen.A = (c4262 a b) := tc_inv a b (p54772 a b)
theorem p54774 : (c4262 a b) = (c9579 a b) := tc_sym (p54764 a b)
theorem p54775 : (c4263 a b) = (c9580 a b) := tc_col a b (p54774 a b) (p14639 a b) (p53356 a b)
theorem p54776 : (c9580 a b) = (c4263 a b) := tc_sym (p54775 a b)
theorem p54780 : (c4263 a b) = (c9580 a b) := tc_sym (p54776 a b)
theorem p54781 : (c4264 a b) = (c9577 a b) := tc_col a b (p54780 a b) (p14641 a b) (p53354 a b)
theorem p54782 : (c9577 a b) = (c4264 a b) := tc_sym (p54781 a b)
theorem p54783 : (c4264 a b) = (c9577 a b) := tc_sym (p54782 a b)
theorem p54784 : (c9573 a b) = (c5798 a b) := tc_col a b (p54783 a b) (p53313 a b) (p53346 a b)
theorem p54785 : (c5798 a b) = (c9573 a b) := tc_sym (p54784 a b)
theorem p54786 : (c9573 a b) = (c5798 a b) := tc_sym (p54785 a b)
theorem p54787 : (c5798 a b) = (c9573 a b) := tc_sym (p54786 a b)
theorem p54788 : (c5798 a b) * TCGen.eval a b TCGen.a = (c4264 a b) := tc_cong a b (p54787 a b) (p53312 a b) rfl
theorem p54789 : (c4264 a b) * TCGen.eval a b TCGen.A = (c5798 a b) := tc_inv a b (p54788 a b)
theorem p54790 : (c5798 a b) = (c9573 a b) := tc_sym (p54786 a b)
theorem p54791 : (c1011 a b) = (c9572 a b) := tc_col a b (p54790 a b) (p23229 a b) (p53311 a b)
theorem p54792 : (c9572 a b) = (c1011 a b) := tc_sym (p54791 a b)
theorem p54793 : (c1011 a b) = (c9572 a b) := tc_sym (p54792 a b)
theorem p54794 : (c1011 a b) * TCGen.eval a b TCGen.A = (c9571 a b) := tc_cong a b (p54793 a b) (p53309 a b) rfl
theorem p54795 : (c9571 a b) * TCGen.eval a b TCGen.a = (c1011 a b) := tc_inv a b (p54794 a b)
theorem p54796 : (c994 a b) * TCGen.eval a b TCGen.b = (c9690 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p1872 a b)) (p1874 a b)) (p363 a b)) (p1903 a b)) (p2663 a b)) (p2745 a b)) (p21136 a b)) (p3032 a b)) (p2973 a b)) (p2975 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c618 a b)) (p11231 a b)) (p11229 a b)) (p26011 a b)) (p51900 a b)) (p54670 a b)) rfl
theorem p54797 : (c9690 a b) * TCGen.eval a b TCGen.B = (c994 a b) := tc_inv a b (p54796 a b)
theorem p54798 : (c6735 a b) * TCGen.eval a b TCGen.A = (c5507 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c619 a b)) (p2869 a b)) (p53439 a b)) (p2877 a b)) (p53401 a b)) (p53402 a b)) (p53710 a b)) (p54667 a b)) (p27201 a b)) (p27200 a b)) (p27202 a b)) (p27204 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c619 a b)) (p2869 a b)) (p2889 a b)) (p21529 a b)) (p53492 a b)) rfl
theorem p54799 : (c6735 a b) = (c5498 a b) := tc_col_i a b (p54798 a b) (p53493 a b) rfl
theorem p54800 : (c5498 a b) = (c6735 a b) := tc_sym (p54799 a b)
theorem p54801 : (c6735 a b) = (c5498 a b) := tc_sym (p54800 a b)
theorem p54802 : (c5498 a b) = (c6735 a b) := tc_sym (p54801 a b)
theorem p54803 : (c7012 a b) = (c6736 a b) := tc_col a b (p54802 a b) (p53495 a b) (p27206 a b)
theorem p54804 : (c6736 a b) = (c7012 a b) := tc_sym (p54803 a b)
theorem p54805 : (c7012 a b) = (c6736 a b) := tc_sym (p54804 a b)
theorem p54806 : (c5498 a b) = (c6735 a b) := tc_sym (p54801 a b)
theorem p54807 : (c5568 a b) = (c6734 a b) := tc_col a b (p54806 a b) (p21768 a b) (p27205 a b)
theorem p54808 : (c6734 a b) = (c5568 a b) := tc_sym (p54807 a b)
theorem p54809 : (c6736 a b) = (c7012 a b) := tc_sym (p54805 a b)
theorem p54810 : (c6736 a b) * TCGen.eval a b TCGen.A = (c2357 a b) := tc_cong a b (p54809 a b) (p36071 a b) rfl
theorem p54811 : (c2357 a b) * TCGen.eval a b TCGen.a = (c6736 a b) := tc_inv a b (p54810 a b)
theorem p54812 : (c6736 a b) = (c7012 a b) := tc_sym (p54805 a b)
theorem p54813 : (c6742 a b) = (c7060 a b) := tc_col a b (p54812 a b) (p27225 a b) (p43704 a b)
theorem p54814 : (c7060 a b) = (c6742 a b) := tc_sym (p54813 a b)
theorem p54815 : (c6736 a b) = (c7012 a b) := tc_sym (p54805 a b)
theorem p54816 : (c6736 a b) * TCGen.eval a b TCGen.B = (c5498 a b) := tc_cong a b (p54815 a b) (p53496 a b) rfl
theorem p54817 : (c5498 a b) * TCGen.eval a b TCGen.b = (c6736 a b) := tc_inv a b (p54816 a b)
theorem p54818 : (c5568 a b) = (c6734 a b) := tc_sym (p54808 a b)
theorem p54819 : (c5568 a b) * TCGen.eval a b TCGen.A = (c6733 a b) := tc_cong a b (p54818 a b) (p27203 a b) rfl
theorem p54820 : (c6733 a b) * TCGen.eval a b TCGen.a = (c5568 a b) := tc_inv a b (p54819 a b)
theorem p54821 : (c5568 a b) * TCGen.eval a b TCGen.B = (c6742 a b) := tc_cong a b rfl (p54189 a b) (p54814 a b)
theorem p54822 : (c6742 a b) * TCGen.eval a b TCGen.b = (c5568 a b) := tc_inv a b (p54821 a b)
theorem p54823 : (c6742 a b) = (c7060 a b) := tc_sym (p54814 a b)
theorem p54824 : (c9149 a b) = (c7061 a b) := tc_col a b (p54823 a b) (p49719 a b) (p28190 a b)
theorem p54825 : (c7061 a b) = (c9149 a b) := tc_sym (p54824 a b)
theorem p54826 : (c9149 a b) = (c7061 a b) := tc_sym (p54825 a b)
theorem p54827 : (c5568 a b) * TCGen.eval a b TCGen.B = (c6742 a b) := tc_inv a b (p54822 a b)
theorem p54828 : (c7061 a b) = (c9149 a b) := tc_sym (p54826 a b)
theorem p54829 : (c7061 a b) * TCGen.eval a b TCGen.a = (c6742 a b) := tc_cong a b (p54828 a b) (p49720 a b) rfl
theorem p54830 : (c6742 a b) * TCGen.eval a b TCGen.A = (c7061 a b) := tc_inv a b (p54829 a b)
theorem p54831 : (c7061 a b) = (c9149 a b) := tc_sym (p54826 a b)
theorem p54832 : (c7062 a b) = (c9148 a b) := tc_col a b (p54831 a b) (p28192 a b) (p49392 a b)
theorem p54833 : (c9148 a b) = (c7062 a b) := tc_sym (p54832 a b)
theorem p54834 : (c7062 a b) = (c9148 a b) := tc_sym (p54833 a b)
theorem p54835 : (c7062 a b) * TCGen.eval a b TCGen.A = (c9147 a b) := tc_cong a b (p54834 a b) (p49390 a b) rfl
theorem p54836 : (c9147 a b) * TCGen.eval a b TCGen.a = (c7062 a b) := tc_inv a b (p54835 a b)
theorem p54837 : (c7062 a b) = (c9148 a b) := tc_sym (p54833 a b)
theorem p54838 : (c9407 a b) = (c8744 a b) := tc_col a b (p54837 a b) (p51694 a b) (p51653 a b)
theorem p54839 : (c8744 a b) = (c9407 a b) := tc_sym (p54838 a b)
theorem p54840 : (c9407 a b) = (c8744 a b) := tc_sym (p54839 a b)
theorem p54841 : (c8744 a b) = (c9407 a b) := tc_sym (p54840 a b)
theorem p54842 : (c8744 a b) * TCGen.eval a b TCGen.A = (c3495 a b) := tc_cong a b (p54841 a b) (p51692 a b) rfl
theorem p54843 : (c3495 a b) * TCGen.eval a b TCGen.a = (c8744 a b) := tc_inv a b (p54842 a b)
theorem p54844 : (c8744 a b) = (c9407 a b) := tc_sym (p54840 a b)
theorem p54845 : (c8744 a b) * TCGen.eval a b TCGen.b = (c7062 a b) := tc_cong a b (p54844 a b) (p51693 a b) rfl
theorem p54846 : (c7062 a b) * TCGen.eval a b TCGen.B = (c8744 a b) := tc_inv a b (p54845 a b)
theorem p54847 : (c1662 a b) * TCGen.eval a b TCGen.b = (c9705 a b) := rfl
theorem p54848 : (c9705 a b) * TCGen.eval a b TCGen.B = (c1662 a b) := tc_inv a b (p54847 a b)
theorem p54849 : (c9705 a b) * TCGen.eval a b TCGen.A = (c9706 a b) := rfl
theorem p54850 : (c9706 a b) * TCGen.eval a b TCGen.a = (c9705 a b) := tc_inv a b (p54849 a b)
theorem p54851 : (c9706 a b) * TCGen.eval a b TCGen.b = (c9707 a b) := rfl
theorem p54852 : (c9707 a b) * TCGen.eval a b TCGen.B = (c9706 a b) := tc_inv a b (p54851 a b)
theorem p54853 : (c9707 a b) * TCGen.eval a b TCGen.a = (c5268 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c619 a b)) (p2869 a b)) (p2879 a b)) (p39766 a b)) (p5150 a b)) (p5152 a b)) (p54847 a b)) (p54849 a b)) (p54851 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c619 a b)) (p2862 a b)) (p2663 a b)) (p2971 a b)) (p42712 a b)) (p40706 a b)) (p40620 a b)) (p19834 a b)) rfl
theorem p54854 : (c5268 a b) * TCGen.eval a b TCGen.A = (c9707 a b) := tc_inv a b (p54853 a b)
theorem p54855 : (c7063 a b) * TCGen.eval a b TCGen.A = (c2777 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c619 a b)) (p2869 a b)) (p2879 a b)) (p39766 a b)) (p5149 a b)) (p35208 a b)) (p5315 a b)) (p19509 a b)) (p15733 a b)) (p25662 a b)) (p29983 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c619 a b)) (p1874 a b)) (p2646 a b)) (p2761 a b)) (p2763 a b)) (p9182 a b)) rfl
theorem p54856 : (c2777 a b) * TCGen.eval a b TCGen.a = (c7063 a b) := tc_inv a b (p54855 a b)
theorem p54857 : (c9095 a b) * TCGen.eval a b TCGen.a = (c9708 a b) := rfl
theorem p54858 : (c9708 a b) * TCGen.eval a b TCGen.A = (c9095 a b) := tc_inv a b (p54857 a b)
theorem p54859 : (c9708 a b) * TCGen.eval a b TCGen.a = (c7795 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c620 a b)) (p1877 a b)) (p1753 a b)) (p2147 a b)) (p2149 a b)) (p21310 a b)) (p7986 a b)) (p48864 a b)) (p48866 a b)) (p54857 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c620 a b)) (p2049 a b)) (p19261 a b)) (p22616 a b)) (p4331 a b)) (p4329 a b)) (p37343 a b)) rfl
theorem p54860 : (c7795 a b) * TCGen.eval a b TCGen.A = (c9708 a b) := tc_inv a b (p54859 a b)
theorem p54861 : (c8020 a b) * TCGen.eval a b TCGen.a = (c2460 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1882 a b)) (p1922 a b)) (p1924 a b)) (p2398 a b)) (p2604 a b)) (p39876 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p21279 a b)) (p21313 a b)) (p28838 a b)) (p8080 a b)) (p8082 a b)) rfl
theorem p54862 : (c8020 a b) = (c1185 a b) := tc_col_i a b (p54861 a b) (p49689 a b) rfl
theorem p54863 : (c1185 a b) = (c8020 a b) := tc_sym (p54862 a b)
theorem p54864 : (c8020 a b) = (c1185 a b) := tc_sym (p54863 a b)
theorem p54865 : (c1185 a b) = (c8020 a b) := tc_sym (p54864 a b)
theorem p54866 : (c8016 a b) = (c893 a b) := tc_col a b (p54865 a b) (p39865 a b) (p39877 a b)
theorem p54867 : (c893 a b) = (c8016 a b) := tc_sym (p54866 a b)
theorem p54868 : (c8016 a b) = (c893 a b) := tc_sym (p54867 a b)
theorem p54869 : (c893 a b) = (c8016 a b) := tc_sym (p54868 a b)
theorem p54870 : (c642 a b) = (c8017 a b) := tc_col a b (p54869 a b) (p23293 a b) (p39867 a b)
theorem p54871 : (c8017 a b) = (c642 a b) := tc_sym (p54870 a b)
theorem p54872 : (c893 a b) = (c8016 a b) := tc_sym (p54868 a b)
theorem p54873 : (c893 a b) * TCGen.eval a b TCGen.b = (c1185 a b) := tc_cong a b (p54872 a b) (p39866 a b) rfl
theorem p54874 : (c1185 a b) * TCGen.eval a b TCGen.B = (c893 a b) := tc_inv a b (p54873 a b)
theorem p54875 : (c642 a b) = (c8017 a b) := tc_sym (p54871 a b)
theorem p54876 : (c8019 a b) = (c8018 a b) := tc_col a b (p54875 a b) (p39873 a b) (p39869 a b)
theorem p54877 : (c8018 a b) = (c8019 a b) := tc_sym (p54876 a b)
theorem p54878 : (c8019 a b) = (c8018 a b) := tc_sym (p54877 a b)
theorem p54879 : (c8018 a b) = (c8019 a b) := tc_sym (p54878 a b)
theorem p54880 : (c8018 a b) * TCGen.eval a b TCGen.b = (c642 a b) := tc_cong a b (p54879 a b) (p39874 a b) rfl
theorem p54881 : (c642 a b) * TCGen.eval a b TCGen.B = (c8018 a b) := tc_inv a b (p54880 a b)
theorem p54882 : (c2455 a b) * TCGen.eval a b TCGen.a = (c2343 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1882 a b)) (p1922 a b)) (p13765 a b)) (p13767 a b)) (p2347 a b)) (p2349 a b)) (p20769 a b)) (p50945 a b)) (p8070 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p21279 a b)) (p21313 a b)) (p28838 a b)) (p7987 a b)) (p7547 a b)) (p7545 a b)) rfl
theorem p54883 : (c2455 a b) = (c2342 a b) := tc_col_i a b (p54882 a b) (p7543 a b) rfl
theorem p54884 : (c2342 a b) = (c2455 a b) := tc_sym (p54883 a b)
theorem p54885 : (c2455 a b) = (c2342 a b) := tc_sym (p54884 a b)
theorem p54886 : (c2342 a b) = (c2455 a b) := tc_sym (p54885 a b)
theorem p54887 : (c2342 a b) * TCGen.eval a b TCGen.A = (c2454 a b) := tc_cong a b (p54886 a b) (p8071 a b) rfl
theorem p54888 : (c2454 a b) * TCGen.eval a b TCGen.a = (c2342 a b) := tc_inv a b (p54887 a b)
theorem p54889 : (c2342 a b) = (c2455 a b) := tc_sym (p54885 a b)
theorem p54890 : (c2352 a b) = (c2456 a b) := tc_col a b (p54889 a b) (p21892 a b) (p8072 a b)
theorem p54891 : (c2456 a b) = (c2352 a b) := tc_sym (p54890 a b)
theorem p54895 : (c2352 a b) = (c2456 a b) := tc_sym (p54891 a b)
theorem p54896 : (c2340 a b) = (c2457 a b) := tc_col a b (p54895 a b) (p21662 a b) (p8074 a b)
theorem p54897 : (c2457 a b) = (c2340 a b) := tc_sym (p54896 a b)
theorem p54898 : (c2340 a b) = (c2457 a b) := tc_sym (p54897 a b)
theorem p54899 : (c2340 a b) * TCGen.eval a b TCGen.a = (c2458 a b) := tc_cong a b (p54898 a b) (p8076 a b) rfl
theorem p54900 : (c2458 a b) * TCGen.eval a b TCGen.A = (c2340 a b) := tc_inv a b (p54899 a b)
theorem p54901 : (c5490 a b) * TCGen.eval a b TCGen.a = (c9709 a b) := rfl
theorem p54903 : (c9709 a b) * TCGen.eval a b TCGen.a = (c9710 a b) := rfl
theorem p54905 : (c9710 a b) * TCGen.eval a b TCGen.b = (c9711 a b) := rfl
theorem p54907 : (c9711 a b) * TCGen.eval a b TCGen.b = (c8425 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1882 a b)) (p1922 a b)) (p1924 a b)) (p21441 a b)) (p54901 a b)) (p54903 a b)) (p54905 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p21279 a b)) (p2150 a b)) (p21322 a b)) (p12873 a b)) (p36756 a b)) (p12666 a b)) (p51494 a b)) (p43399 a b)) rfl
theorem p54909 : (c3349 a b) * TCGen.eval a b TCGen.a = (c9712 a b) := rfl
theorem p54910 : (c9712 a b) * TCGen.eval a b TCGen.A = (c3349 a b) := tc_inv a b (p54909 a b)
theorem p54911 : (c9712 a b) * TCGen.eval a b TCGen.a = (c9713 a b) := rfl
theorem p54913 : (c9713 a b) * TCGen.eval a b TCGen.B = (c8426 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1882 a b)) (p1922 a b)) (p23329 a b)) (p10822 a b)) (p54909 a b)) (p54911 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1879 a b)) (p2147 a b)) (p21322 a b)) (p12873 a b)) (p12875 a b)) (p37056 a b)) (p51494 a b)) (p43399 a b)) (p43401 a b)) rfl
theorem p54915 : (c5479 a b) * TCGen.eval a b TCGen.a = (c9714 a b) := rfl
theorem p54916 : (c9714 a b) * TCGen.eval a b TCGen.A = (c5479 a b) := tc_inv a b (p54915 a b)
theorem p54917 : (c9714 a b) * TCGen.eval a b TCGen.b = (c9715 a b) := rfl
theorem p54918 : (c9715 a b) * TCGen.eval a b TCGen.B = (c9714 a b) := tc_inv a b (p54917 a b)
theorem p54919 : (c9715 a b) * TCGen.eval a b TCGen.a = (c9716 a b) := rfl
theorem p54920 : (c9716 a b) * TCGen.eval a b TCGen.A = (c9715 a b) := tc_inv a b (p54919 a b)
theorem p54921 : (c9716 a b) * TCGen.eval a b TCGen.B = (c9717 a b) := rfl
theorem p54922 : (c9717 a b) * TCGen.eval a b TCGen.b = (c9716 a b) := tc_inv a b (p54921 a b)
theorem p54923 : (c9717 a b) * TCGen.eval a b TCGen.a = (c5644 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1882 a b)) (p21265 a b)) (p21254 a b)) (p21290 a b)) (p54915 a b)) (p54917 a b)) (p54919 a b)) (p54921 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1879 a b)) (p1754 a b)) (p1996 a b)) (p1986 a b)) (p13386 a b)) (p21923 a b)) (p27129 a b)) rfl
theorem p54924 : (c5644 a b) * TCGen.eval a b TCGen.A = (c9717 a b) := tc_inv a b (p54923 a b)
theorem p54925 : (c4139 a b) * TCGen.eval a b TCGen.a = (c9718 a b) := rfl
theorem p54926 : (c9718 a b) * TCGen.eval a b TCGen.A = (c4139 a b) := tc_inv a b (p54925 a b)
theorem p54927 : (c9718 a b) * TCGen.eval a b TCGen.b = (c9719 a b) := rfl
theorem p54929 : (c9719 a b) * TCGen.eval a b TCGen.A = (c9720 a b) := rfl
theorem p54931 : (c9720 a b) * TCGen.eval a b TCGen.b = (c9721 a b) := rfl
theorem p54933 : (c9721 a b) * TCGen.eval a b TCGen.a = (c9722 a b) := rfl
theorem p54934 : (c9722 a b) * TCGen.eval a b TCGen.A = (c9721 a b) := tc_inv a b (p54933 a b)
theorem p54935 : (c9722 a b) * TCGen.eval a b TCGen.b = (c9723 a b) := rfl
theorem p54936 : (c9723 a b) * TCGen.eval a b TCGen.B = (c9722 a b) := tc_inv a b (p54935 a b)
theorem p54937 : (c9723 a b) * TCGen.eval a b TCGen.A = (c6694 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1882 a b)) (p21265 a b)) (p14185 a b)) (p21259 a b)) (p54925 a b)) (p54927 a b)) (p54929 a b)) (p54931 a b)) (p54933 a b)) (p54935 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p21279 a b)) (p21310 a b)) (p7547 a b)) (p7545 a b)) (p41435 a b)) rfl
theorem p54938 : (c6694 a b) * TCGen.eval a b TCGen.a = (c9723 a b) := tc_inv a b (p54937 a b)
theorem p54939 : (c4137 a b) * TCGen.eval a b TCGen.a = (c4252 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1882 a b)) (p21265 a b)) (p14185 a b)) (p14183 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1879 a b)) (p1755 a b)) (p1757 a b)) (p13755 a b)) (p6334 a b)) (p6338 a b)) (p8030 a b)) (p8022 a b)) (p8024 a b)) (p26885 a b)) (p26887 a b)) rfl
theorem p54940 : (c4137 a b) = (c6715 a b) := tc_col_i a b (p54939 a b) (p26861 a b) rfl
theorem p54941 : (c6715 a b) = (c4137 a b) := tc_sym (p54940 a b)
theorem p54942 : (c4137 a b) = (c6715 a b) := tc_sym (p54941 a b)
theorem p54943 : (c4137 a b) * TCGen.eval a b TCGen.a = (c4252 a b) := tc_cong a b (p54942 a b) (p26862 a b) rfl
theorem p54944 : (c4252 a b) * TCGen.eval a b TCGen.A = (c4137 a b) := tc_inv a b (p54943 a b)
theorem p54945 : (c5480 a b) * TCGen.eval a b TCGen.B = (c2222 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1882 a b)) (p1884 a b)) (p1934 a b)) (p2158 a b)) (p21254 a b)) (p21290 a b)) (p21292 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c621 a b)) (p1879 a b)) (p2147 a b)) (p2149 a b)) (p21313 a b)) (p23306 a b)) (p28819 a b)) (p28858 a b)) (p7074 a b)) rfl
theorem p54946 : (c5480 a b) = (c2283 a b) := tc_col_i a b (p54945 a b) (p7242 a b) rfl
theorem p54947 : (c2283 a b) = (c5480 a b) := tc_sym (p54946 a b)
theorem p54948 : (c5480 a b) = (c2283 a b) := tc_sym (p54947 a b)
theorem p54949 : (c2283 a b) = (c5480 a b) := tc_sym (p54948 a b)
theorem p54950 : (c2285 a b) = (c5481 a b) := tc_col a b (p54949 a b) (p7246 a b) (p21294 a b)
theorem p54951 : (c5481 a b) = (c2285 a b) := tc_sym (p54950 a b)
theorem p54952 : (c2283 a b) = (c5480 a b) := tc_sym (p54948 a b)
theorem p54953 : (c2283 a b) * TCGen.eval a b TCGen.b = (c5479 a b) := tc_cong a b (p54952 a b) (p21293 a b) rfl
theorem p54954 : (c5479 a b) * TCGen.eval a b TCGen.B = (c2283 a b) := tc_inv a b (p54953 a b)
theorem p54955 : (c2285 a b) = (c5481 a b) := tc_sym (p54951 a b)
theorem p54956 : (c8902 a b) = (c3725 a b) := tc_col a b (p54955 a b) (p47307 a b) (p37896 a b)
theorem p54957 : (c3725 a b) = (c8902 a b) := tc_sym (p54956 a b)
theorem p54958 : (c8902 a b) = (c3725 a b) := tc_sym (p54957 a b)
theorem p54959 : (c3725 a b) = (c8902 a b) := tc_sym (p54958 a b)
theorem p54960 : (c8912 a b) = (c8901 a b) := tc_col a b (p54959 a b) (p49563 a b) (p47305 a b)
theorem p54961 : (c8901 a b) = (c8912 a b) := tc_sym (p54960 a b)
theorem p54962 : (c8912 a b) = (c8901 a b) := tc_sym (p54961 a b)
theorem p54963 : (c3725 a b) = (c8902 a b) := tc_sym (p54958 a b)
theorem p54964 : (c3725 a b) * TCGen.eval a b TCGen.b = (c2285 a b) := tc_cong a b (p54963 a b) (p47306 a b) rfl
theorem p54965 : (c2285 a b) * TCGen.eval a b TCGen.B = (c3725 a b) := tc_inv a b (p54964 a b)
theorem p54966 : (c8901 a b) = (c8912 a b) := tc_sym (p54962 a b)
theorem p54967 : (c8901 a b) * TCGen.eval a b TCGen.a = (c3725 a b) := tc_cong a b (p54966 a b) (p49564 a b) rfl
theorem p54968 : (c3725 a b) * TCGen.eval a b TCGen.A = (c8901 a b) := tc_inv a b (p54967 a b)
theorem p54969 : (c8901 a b) = (c8912 a b) := tc_sym (p54962 a b)
theorem p54970 : (c8900 a b) = (c8911 a b) := tc_col a b (p54969 a b) (p47303 a b) (p47346 a b)
theorem p54971 : (c8911 a b) = (c8900 a b) := tc_sym (p54970 a b)
theorem p54972 : (c8901 a b) = (c8912 a b) := tc_sym (p54962 a b)
theorem p54973 : (c8901 a b) * TCGen.eval a b TCGen.B = (c9184 a b) := tc_cong a b (p54972 a b) (p49663 a b) rfl
theorem p54975 : (c8900 a b) = (c8911 a b) := tc_sym (p54971 a b)
theorem p54976 : (c8900 a b) * TCGen.eval a b TCGen.b = (c8910 a b) := tc_cong a b (p54975 a b) (p47344 a b) rfl
theorem p54978 : (c6343 a b) * TCGen.eval a b TCGen.a = (c9724 a b) := rfl
theorem p54979 : (c9724 a b) * TCGen.eval a b TCGen.A = (c6343 a b) := tc_inv a b (p54978 a b)
theorem p54980 : (c9724 a b) * TCGen.eval a b TCGen.b = (c4763 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c622 a b)) (p1881 a b)) (p1882 a b)) (p21265 a b)) (p21254 a b)) (p2416 a b)) (p2418 a b)) (p49900 a b)) (p54978 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c622 a b)) (p5221 a b)) (p53767 a b)) (p53792 a b)) rfl
theorem p54981 : (c4763 a b) * TCGen.eval a b TCGen.B = (c9724 a b) := tc_inv a b (p54980 a b)
theorem p54982 : (c5640 a b) * TCGen.eval a b TCGen.a = (c9725 a b) := rfl
theorem p54983 : (c9725 a b) * TCGen.eval a b TCGen.A = (c5640 a b) := tc_inv a b (p54982 a b)
theorem p54984 : (c9725 a b) * TCGen.eval a b TCGen.b = (c9726 a b) := rfl
theorem p54986 : (c9726 a b) * TCGen.eval a b TCGen.b = (c9727 a b) := rfl
theorem p54987 : (c9727 a b) * TCGen.eval a b TCGen.B = (c9726 a b) := tc_inv a b (p54986 a b)
theorem p54988 : (c9727 a b) * TCGen.eval a b TCGen.a = (c7171 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c622 a b)) (p1881 a b)) (p1879 a b)) (p2147 a b)) (p16408 a b)) (p21328 a b)) (p27198 a b)) (p54982 a b)) (p54984 a b)) (p54986 a b)) (path_step a b (path_step a b (path_nil a b (c622 a b)) (p5221 a b)) (p53842 a b)) rfl
theorem p54989 : (c7171 a b) * TCGen.eval a b TCGen.A = (c9727 a b) := tc_inv a b (p54988 a b)
theorem p54990 : (c9725 a b) * TCGen.eval a b TCGen.B = (c9728 a b) := rfl
theorem p54991 : (c9728 a b) * TCGen.eval a b TCGen.b = (c9725 a b) := tc_inv a b (p54990 a b)
theorem p54992 : (c9728 a b) * TCGen.eval a b TCGen.B = (c9727 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c622 a b)) (p1881 a b)) (p21279 a b)) (p2150 a b)) (p16408 a b)) (p29905 a b)) (p29912 a b)) (p54982 a b)) (p54990 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c622 a b)) (p13767 a b)) (p44133 a b)) (p54989 a b)) rfl
theorem p54993 : (c9727 a b) * TCGen.eval a b TCGen.b = (c9728 a b) := tc_inv a b (p54992 a b)
theorem p54994 : (c9691 a b) * TCGen.eval a b TCGen.a = (c7171 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c622 a b)) (p1881 a b)) (p1882 a b)) (p21265 a b)) (p2157 a b)) (p1936 a b)) (p2228 a b)) (p40608 a b)) (p40707 a b)) (p42711 a b)) (p2973 a b)) (p2975 a b)) (p54796 a b)) (p54672 a b)) (path_step a b (path_step a b (path_nil a b (c622 a b)) (p5221 a b)) (p53842 a b)) rfl
theorem p54995 : (c9691 a b) = (c9727 a b) := tc_col_i a b (p54994 a b) (p54989 a b) rfl
theorem p54996 : (c9727 a b) = (c9691 a b) := tc_sym (p54995 a b)
theorem p54997 : (c9691 a b) = (c9727 a b) := tc_sym (p54996 a b)
theorem p54998 : (c9691 a b) * TCGen.eval a b TCGen.a = (c7171 a b) := tc_cong a b (p54997 a b) (p54988 a b) rfl
theorem p54999 : (c7171 a b) * TCGen.eval a b TCGen.A = (c9691 a b) := tc_inv a b (p54998 a b)
theorem p55000 : (c9691 a b) = (c9727 a b) := tc_sym (p54996 a b)
theorem p55001 : (c9692 a b) = (c9728 a b) := tc_col a b (p55000 a b) (p54674 a b) (p54993 a b)
theorem p55002 : (c9728 a b) = (c9692 a b) := tc_sym (p55001 a b)
theorem p55003 : (c9691 a b) = (c9727 a b) := tc_sym (p54996 a b)
theorem p55004 : (c9691 a b) * TCGen.eval a b TCGen.B = (c9726 a b) := tc_cong a b (p55003 a b) (p54987 a b) rfl
theorem p55005 : (c9726 a b) * TCGen.eval a b TCGen.b = (c9691 a b) := tc_inv a b (p55004 a b)
theorem p55006 : (c9692 a b) = (c9728 a b) := tc_sym (p55002 a b)
theorem p55007 : (c9692 a b) * TCGen.eval a b TCGen.b = (c9725 a b) := tc_cong a b (p55006 a b) (p54991 a b) rfl
theorem p55008 : (c9725 a b) * TCGen.eval a b TCGen.B = (c9692 a b) := tc_inv a b (p55007 a b)
theorem p55009 : (c9724 a b) * TCGen.eval a b TCGen.a = (c9729 a b) := rfl
theorem p55010 : (c9729 a b) * TCGen.eval a b TCGen.A = (c9724 a b) := tc_inv a b (p55009 a b)
theorem p55011 : (c9729 a b) * TCGen.eval a b TCGen.a = (c818 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p1922 a b)) (p13765 a b)) (p5221 a b)) (p5219 a b)) (p53795 a b)) (p54981 a b)) (p55009 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p21265 a b)) (p14185 a b)) (p49877 a b)) (p2418 a b)) rfl
theorem p55012 : (c818 a b) * TCGen.eval a b TCGen.A = (c9729 a b) := tc_inv a b (p55011 a b)
theorem p55013 : (c5490 a b) * TCGen.eval a b TCGen.A = (c3348 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p1922 a b)) (p1924 a b)) (p1926 a b)) (p1927 a b)) (p21441 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p1922 a b)) (p23329 a b)) (p10823 a b)) (p10824 a b)) (p10822 a b)) (p10820 a b)) rfl
theorem p55014 : (c5490 a b) = (c3349 a b) := tc_col_i a b (p55013 a b) (p10819 a b) rfl
theorem p55015 : (c3349 a b) = (c5490 a b) := tc_sym (p55014 a b)
theorem p55016 : (c5490 a b) = (c3349 a b) := tc_sym (p55015 a b)
theorem p55017 : (c3349 a b) = (c5490 a b) := tc_sym (p55016 a b)
theorem p55018 : (c9712 a b) = (c9709 a b) := tc_col a b (p55017 a b) (p54909 a b) (p54901 a b)
theorem p55019 : (c9709 a b) = (c9712 a b) := tc_sym (p55018 a b)
theorem p55020 : (c9712 a b) = (c9709 a b) := tc_sym (p55019 a b)
theorem p55021 : (c3349 a b) = (c5490 a b) := tc_sym (p55016 a b)
theorem p55022 : (c5486 a b) = (c641 a b) := tc_col a b (p55021 a b) (p23334 a b) (p21442 a b)
theorem p55023 : (c641 a b) = (c5486 a b) := tc_sym (p55022 a b)
theorem p55024 : (c5486 a b) = (c641 a b) := tc_sym (p55023 a b)
theorem p55025 : (c9709 a b) = (c9712 a b) := tc_sym (p55020 a b)
theorem p55026 : (c9710 a b) = (c9713 a b) := tc_col a b (p55025 a b) (p54903 a b) (p54911 a b)
theorem p55027 : (c9713 a b) = (c9710 a b) := tc_sym (p55026 a b)
theorem p55028 : (c9709 a b) = (c9712 a b) := tc_sym (p55020 a b)
theorem p55029 : (c9709 a b) * TCGen.eval a b TCGen.A = (c3349 a b) := tc_cong a b (p55028 a b) (p54910 a b) rfl
theorem p55030 : (c3349 a b) * TCGen.eval a b TCGen.a = (c9709 a b) := tc_inv a b (p55029 a b)
theorem p55031 : (c641 a b) = (c5486 a b) := tc_sym (p55024 a b)
theorem p55032 : (c813 a b) = (c5487 a b) := tc_col a b (p55031 a b) (p2398 a b) (p21432 a b)
theorem p55033 : (c5487 a b) = (c813 a b) := tc_sym (p55032 a b)
theorem p55034 : (c641 a b) = (c5486 a b) := tc_sym (p55024 a b)
theorem p55035 : (c641 a b) * TCGen.eval a b TCGen.b = (c3349 a b) := tc_cong a b (p55034 a b) (p23335 a b) rfl
theorem p55036 : (c3349 a b) * TCGen.eval a b TCGen.B = (c641 a b) := tc_inv a b (p55035 a b)
theorem p55037 : (c9710 a b) = (c9713 a b) := tc_sym (p55027 a b)
theorem p55038 : (c9710 a b) * TCGen.eval a b TCGen.B = (c8426 a b) := tc_cong a b (p55037 a b) (p54913 a b) rfl
theorem p55040 : (c813 a b) = (c5487 a b) := tc_sym (p55033 a b)
theorem p55041 : (c5489 a b) = (c2642 a b) := tc_col a b (p55040 a b) (p21438 a b) (p50973 a b)
theorem p55042 : (c2642 a b) = (c5489 a b) := tc_sym (p55041 a b)
theorem p55043 : (c5489 a b) = (c2642 a b) := tc_sym (p55042 a b)
theorem p55044 : (c2642 a b) = (c5489 a b) := tc_sym (p55043 a b)
theorem p55045 : (c2642 a b) * TCGen.eval a b TCGen.b = (c813 a b) := tc_cong a b (p55044 a b) (p21439 a b) rfl
theorem p55046 : (c813 a b) * TCGen.eval a b TCGen.B = (c2642 a b) := tc_inv a b (p55045 a b)
theorem p55047 : (c9709 a b) * TCGen.eval a b TCGen.b = (c7201 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p1922 a b)) (p1924 a b)) (p55035 a b)) (p55030 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p1884 a b)) (p1934 a b)) (p2112 a b)) (p7414 a b)) (p20673 a b)) (p30548 a b)) (p30546 a b)) rfl
theorem p55049 : (c9709 a b) * TCGen.eval a b TCGen.B = (c1311 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p1922 a b)) (p23329 a b)) (p10822 a b)) (p55030 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p21265 a b)) (p2157 a b)) (p2112 a b)) (p2110 a b)) (p21247 a b)) (p30548 a b)) (p54021 a b)) rfl
theorem p55050 : (c9709 a b) = (c1312 a b) := tc_col_i a b (p55049 a b) (p3917 a b) rfl
theorem p55051 : (c1312 a b) = (c9709 a b) := tc_sym (p55050 a b)
theorem p55052 : (c9709 a b) = (c1312 a b) := tc_sym (p55051 a b)
theorem p55053 : (c1312 a b) = (c9709 a b) := tc_sym (p55052 a b)
theorem p55054 : (c1313 a b) = (c9710 a b) := tc_col a b (p55053 a b) (p3919 a b) (p54903 a b)
theorem p55055 : (c9710 a b) = (c1313 a b) := tc_sym (p55054 a b)
theorem p55056 : (c1312 a b) = (c9709 a b) := tc_sym (p55052 a b)
theorem p55057 : (c1312 a b) * TCGen.eval a b TCGen.A = (c3349 a b) := tc_cong a b (p55056 a b) (p55029 a b) rfl
theorem p55058 : (c3349 a b) * TCGen.eval a b TCGen.a = (c1312 a b) := tc_inv a b (p55057 a b)
theorem p55059 : (c1312 a b) = (c9709 a b) := tc_sym (p55052 a b)
theorem p55060 : (c1312 a b) * TCGen.eval a b TCGen.b = (c7201 a b) := tc_cong a b (p55059 a b) (p55047 a b) rfl
theorem p55061 : (c7201 a b) * TCGen.eval a b TCGen.B = (c1312 a b) := tc_inv a b (p55060 a b)
theorem p55062 : (c1313 a b) = (c9710 a b) := tc_sym (p55055 a b)
theorem p55063 : (c1314 a b) = (c9711 a b) := tc_col a b (p55062 a b) (p3921 a b) (p54905 a b)
theorem p55064 : (c9711 a b) = (c1314 a b) := tc_sym (p55063 a b)
theorem p55065 : (c1313 a b) = (c9710 a b) := tc_sym (p55055 a b)
theorem p55066 : (c1313 a b) * TCGen.eval a b TCGen.B = (c8426 a b) := tc_cong a b (p55065 a b) (p55038 a b) rfl
theorem p55067 : (c8426 a b) * TCGen.eval a b TCGen.b = (c1313 a b) := tc_inv a b (p55066 a b)
theorem p55068 : (c1314 a b) = (c9711 a b) := tc_sym (p55064 a b)
theorem p55069 : (c1314 a b) * TCGen.eval a b TCGen.b = (c8425 a b) := tc_cong a b (p55068 a b) (p54907 a b) rfl
theorem p55070 : (c8425 a b) * TCGen.eval a b TCGen.B = (c1314 a b) := tc_inv a b (p55069 a b)
theorem p55071 : (c8018 a b) * TCGen.eval a b TCGen.a = (c936 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p1922 a b)) (p1924 a b)) (p1926 a b)) (p54881 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p21265 a b)) (p21254 a b)) (p21290 a b)) (p49930 a b)) (p50833 a b)) (p50829 a b)) (p50818 a b)) (p12864 a b)) (p8031 a b)) (p2802 a b)) (p2800 a b)) rfl
theorem p55072 : (c8018 a b) = (c935 a b) := tc_col_i a b (p55071 a b) (p2798 a b) rfl
theorem p55073 : (c935 a b) = (c8018 a b) := tc_sym (p55072 a b)
theorem p55074 : (c8018 a b) = (c935 a b) := tc_sym (p55073 a b)
theorem p55075 : (c935 a b) = (c8018 a b) := tc_sym (p55074 a b)
theorem p55076 : (c935 a b) * TCGen.eval a b TCGen.b = (c642 a b) := tc_cong a b (p55075 a b) (p54880 a b) rfl
theorem p55077 : (c642 a b) * TCGen.eval a b TCGen.B = (c935 a b) := tc_inv a b (p55076 a b)
theorem p55078 : (c935 a b) = (c8018 a b) := tc_sym (p55074 a b)
theorem p55079 : (c934 a b) = (c8002 a b) := tc_col a b (p55078 a b) (p2796 a b) (p39871 a b)
theorem p55080 : (c8002 a b) = (c934 a b) := tc_sym (p55079 a b)
theorem p55081 : (c934 a b) = (c8002 a b) := tc_sym (p55080 a b)
theorem p55082 : (c933 a b) = (c8001 a b) := tc_col a b (p55081 a b) (p2794 a b) (p39805 a b)
theorem p55083 : (c8001 a b) = (c933 a b) := tc_sym (p55082 a b)
theorem p55084 : (c934 a b) = (c8002 a b) := tc_sym (p55080 a b)
theorem p55085 : (c934 a b) * TCGen.eval a b TCGen.B = (c643 a b) := tc_cong a b (p55084 a b) (p39806 a b) rfl
theorem p55086 : (c643 a b) * TCGen.eval a b TCGen.b = (c934 a b) := tc_inv a b (p55085 a b)
theorem p55087 : (c933 a b) = (c8001 a b) := tc_sym (p55083 a b)
theorem p55088 : (c932 a b) = (c8000 a b) := tc_col a b (p55087 a b) (p2792 a b) (p39803 a b)
theorem p55089 : (c8000 a b) = (c932 a b) := tc_sym (p55088 a b)
theorem p55090 : (c932 a b) = (c8000 a b) := tc_sym (p55089 a b)
theorem p55091 : (c926 a b) = (c7999 a b) := tc_col a b (p55090 a b) (p2790 a b) (p39801 a b)
theorem p55092 : (c7999 a b) = (c926 a b) := tc_sym (p55091 a b)
theorem p55093 : (c926 a b) = (c7999 a b) := tc_sym (p55092 a b)
theorem p55094 : (c1017 a b) = (c7998 a b) := tc_col a b (p55093 a b) (p5849 a b) (p39799 a b)
theorem p55095 : (c7998 a b) = (c1017 a b) := tc_sym (p55094 a b)
theorem p55096 : (c1017 a b) = (c7998 a b) := tc_sym (p55095 a b)
theorem p55097 : (c3607 a b) = (c7997 a b) := tc_col a b (p55096 a b) (p25712 a b) (p39797 a b)
theorem p55098 : (c7997 a b) = (c3607 a b) := tc_sym (p55097 a b)
theorem p55099 : (c3607 a b) = (c7997 a b) := tc_sym (p55098 a b)
theorem p55100 : (c3632 a b) = (c7996 a b) := tc_col a b (p55099 a b) (p11787 a b) (p39795 a b)
theorem p55101 : (c7996 a b) = (c3632 a b) := tc_sym (p55100 a b)
theorem p55102 : (c3632 a b) = (c7996 a b) := tc_sym (p55101 a b)
theorem p55103 : (c3729 a b) = (c7995 a b) := tc_col a b (p55102 a b) (p31944 a b) (p39793 a b)
theorem p55104 : (c7995 a b) = (c3729 a b) := tc_sym (p55103 a b)
theorem p55105 : (c3729 a b) = (c7995 a b) := tc_sym (p55104 a b)
theorem p55106 : (c6345 a b) = (c7985 a b) := tc_col a b (p55105 a b) (p31950 a b) (p39791 a b)
theorem p55107 : (c7985 a b) = (c6345 a b) := tc_sym (p55106 a b)
theorem p55108 : (c6345 a b) = (c7985 a b) := tc_sym (p55107 a b)
theorem p55109 : (c6345 a b) * TCGen.eval a b TCGen.a = (c1711 a b) := tc_cong a b (p55108 a b) (p39742 a b) rfl
theorem p55110 : (c1711 a b) * TCGen.eval a b TCGen.A = (c6345 a b) := tc_inv a b (p55109 a b)
theorem p55111 : (c6345 a b) = (c7985 a b) := tc_sym (p55107 a b)
theorem p55112 : (c6344 a b) = (c7994 a b) := tc_col a b (p55111 a b) (p25126 a b) (p39783 a b)
theorem p55113 : (c7994 a b) = (c6344 a b) := tc_sym (p55112 a b)
theorem p55114 : (c6345 a b) = (c7985 a b) := tc_sym (p55107 a b)
theorem p55115 : (c6345 a b) * TCGen.eval a b TCGen.b = (c6057 a b) := tc_cong a b (p55114 a b) (p49936 a b) rfl
theorem p55116 : (c6057 a b) * TCGen.eval a b TCGen.B = (c6345 a b) := tc_inv a b (p55115 a b)
theorem p55117 : (c6344 a b) = (c7994 a b) := tc_sym (p55113 a b)
theorem p55118 : (c6344 a b) * TCGen.eval a b TCGen.A = (c8007 a b) := tc_cong a b (p55117 a b) (p39824 a b) rfl
theorem p55119 : (c8007 a b) * TCGen.eval a b TCGen.a = (c6344 a b) := tc_inv a b (p55118 a b)
theorem p55120 : (c9283 a b) * TCGen.eval a b TCGen.b = (c4300 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p1922 a b)) (p1924 a b)) (p55035 a b)) (p10821 a b)) (p43520 a b)) (p43522 a b)) (p50649 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c623 a b)) (p1884 a b)) (p1934 a b)) (p2158 a b)) (p14185 a b)) (p14183 a b)) (p14181 a b)) (p14186 a b)) (p14726 a b)) rfl
theorem p55121 : (c9283 a b) = (c5788 a b) := tc_col_i a b (p55120 a b) (p23199 a b) rfl
theorem p55122 : (c5788 a b) = (c9283 a b) := tc_sym (p55121 a b)
theorem p55123 : (c9283 a b) = (c5788 a b) := tc_sym (p55122 a b)
theorem p55124 : (c5788 a b) = (c9283 a b) := tc_sym (p55123 a b)
theorem p55125 : (c5787 a b) = (c9285 a b) := tc_col a b (p55124 a b) (p23197 a b) (p50654 a b)
theorem p55126 : (c9285 a b) = (c5787 a b) := tc_sym (p55125 a b)
theorem p55127 : (c5788 a b) = (c9283 a b) := tc_sym (p55123 a b)
theorem p55128 : (c5788 a b) * TCGen.eval a b TCGen.A = (c8058 a b) := tc_cong a b (p55127 a b) (p50647 a b) rfl
theorem p55129 : (c8058 a b) * TCGen.eval a b TCGen.a = (c5788 a b) := tc_inv a b (p55128 a b)
theorem p55130 : (c5788 a b) = (c9283 a b) := tc_sym (p55123 a b)
theorem p55131 : (c5788 a b) * TCGen.eval a b TCGen.B = (c4567 a b) := tc_cong a b (p55130 a b) (p50648 a b) rfl
theorem p55132 : (c4567 a b) * TCGen.eval a b TCGen.b = (c5788 a b) := tc_inv a b (p55131 a b)
theorem p55133 : (c5787 a b) = (c9285 a b) := tc_sym (p55126 a b)
theorem p55134 : (c5787 a b) * TCGen.eval a b TCGen.b = (c9286 a b) := tc_cong a b (p55133 a b) (p50656 a b) rfl
theorem p55135 : (c9286 a b) * TCGen.eval a b TCGen.B = (c5787 a b) := tc_inv a b (p55134 a b)
theorem p55136 : (c9673 a b) * TCGen.eval a b TCGen.A = (c9730 a b) := rfl
theorem p55137 : (c9730 a b) * TCGen.eval a b TCGen.a = (c9673 a b) := tc_inv a b (p55136 a b)
theorem p55139 : (c9673 a b) * TCGen.eval a b TCGen.a = (c9731 a b) := rfl
theorem p55140 : (c9731 a b) * TCGen.eval a b TCGen.A = (c9673 a b) := tc_inv a b (p55139 a b)
theorem p55141 : (c9731 a b) * TCGen.eval a b TCGen.b = (c9732 a b) := rfl
theorem p55143 : (c9732 a b) * TCGen.eval a b TCGen.b = (c9733 a b) := rfl
theorem p55145 : (c9733 a b) * TCGen.eval a b TCGen.a = (c8463 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p53710 a b)) (p54667 a b)) (p54663 a b)) (p55139 a b)) (p55141 a b)) (p55143 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p2878 a b)) (p1869 a b)) (p21711 a b)) (p54462 a b)) (p43786 a b)) rfl
theorem p55146 : (c8463 a b) * TCGen.eval a b TCGen.A = (c9733 a b) := tc_inv a b (p55145 a b)
theorem p55147 : (c9731 a b) * TCGen.eval a b TCGen.B = (c9734 a b) := rfl
theorem p55148 : (c9734 a b) * TCGen.eval a b TCGen.b = (c9731 a b) := tc_inv a b (p55147 a b)
theorem p55149 : (c9734 a b) * TCGen.eval a b TCGen.B = (c9733 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p53710 a b)) (p54377 a b)) (p54473 a b)) (p55139 a b)) (p55147 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p2002 a b)) (p1866 a b)) (p21711 a b)) (p54459 a b)) (p43783 a b)) (p55146 a b)) rfl
theorem p55150 : (c9733 a b) * TCGen.eval a b TCGen.b = (c9734 a b) := tc_inv a b (p55149 a b)
theorem p55151 : (c9679 a b) * TCGen.eval a b TCGen.a = (c5618 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p53710 a b)) (p53712 a b)) (p53782 a b)) (p54423 a b)) (p54535 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p2002 a b)) (p1865 a b)) (p1863 a b)) (p1986 a b)) (p13386 a b)) (p21923 a b)) (p21920 a b)) (p53405 a b)) (p21940 a b)) (p21942 a b)) rfl
theorem p55152 : (c9679 a b) = (c8343 a b) := tc_col_i a b (p55151 a b) (p42779 a b) rfl
theorem p55153 : (c8343 a b) = (c9679 a b) := tc_sym (p55152 a b)
theorem p55154 : (c9679 a b) = (c8343 a b) := tc_sym (p55153 a b)
theorem p55155 : (c8343 a b) = (c9679 a b) := tc_sym (p55154 a b)
theorem p55156 : (c8343 a b) * TCGen.eval a b TCGen.A = (c9671 a b) := tc_cong a b (p55155 a b) (p54536 a b) rfl
theorem p55157 : (c9671 a b) * TCGen.eval a b TCGen.a = (c8343 a b) := tc_inv a b (p55156 a b)
theorem p55158 : (c9478 a b) * TCGen.eval a b TCGen.A = (c9735 a b) := rfl
theorem p55159 : (c9735 a b) * TCGen.eval a b TCGen.a = (c9478 a b) := tc_inv a b (p55158 a b)
theorem p55161 : (c8746 a b) * TCGen.eval a b TCGen.a = (c9736 a b) := rfl
theorem p55163 : (c9736 a b) * TCGen.eval a b TCGen.b = (c9737 a b) := rfl
theorem p55165 : (c9737 a b) * TCGen.eval a b TCGen.b = (c9738 a b) := rfl
theorem p55167 : (c9738 a b) * TCGen.eval a b TCGen.a = (c9739 a b) := rfl
theorem p55169 : (c9739 a b) * TCGen.eval a b TCGen.a = (c2620 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p53710 a b)) (p53712 a b)) (p24677 a b)) (p48316 a b)) (p49305 a b)) (p55161 a b)) (p55163 a b)) (p55165 a b)) (p55167 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p2878 a b)) (p1869 a b)) (p21711 a b)) (p53428 a b)) (p8952 a b)) (p8632 a b)) rfl
theorem p55170 : (c2620 a b) * TCGen.eval a b TCGen.A = (c9739 a b) := tc_inv a b (p55169 a b)
theorem p55171 : (c9589 a b) * TCGen.eval a b TCGen.B = (c6310 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p53710 a b)) (p53712 a b)) (p24678 a b)) (p51262 a b)) (p51263 a b)) (p16312 a b)) (p53854 a b)) (p26846 a b)) (p26845 a b)) (p53847 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p53710 a b)) (p54667 a b)) (p27201 a b)) (p28669 a b)) (p28668 a b)) rfl
theorem p55172 : (c9589 a b) = (c6637 a b) := tc_col_i a b (p55171 a b) (p41458 a b) rfl
theorem p55173 : (c6637 a b) = (c9589 a b) := tc_sym (p55172 a b)
theorem p55174 : (c9589 a b) = (c6637 a b) := tc_sym (p55173 a b)
theorem p55175 : (c6637 a b) = (c9589 a b) := tc_sym (p55174 a b)
theorem p55176 : (c6686 a b) = (c6709 a b) := tc_col a b (p55175 a b) (p26684 a b) (p53848 a b)
theorem p55177 : (c6709 a b) = (c6686 a b) := tc_sym (p55176 a b)
theorem p55178 : (c6637 a b) = (c9589 a b) := tc_sym (p55174 a b)
theorem p55179 : (c5037 a b) = (c9590 a b) := tc_col a b (p55178 a b) (p26759 a b) (p53687 a b)
theorem p55180 : (c9590 a b) = (c5037 a b) := tc_sym (p55179 a b)
theorem p55181 : (c6686 a b) = (c6709 a b) := tc_sym (p55177 a b)
theorem p55182 : (c6686 a b) * TCGen.eval a b TCGen.A = (c6708 a b) := tc_cong a b (p55181 a b) (p26846 a b) rfl
theorem p55183 : (c6708 a b) * TCGen.eval a b TCGen.a = (c6686 a b) := tc_inv a b (p55182 a b)
theorem p55184 : (c6686 a b) = (c6709 a b) := tc_sym (p55177 a b)
theorem p55185 : (c6685 a b) = (c4744 a b) := tc_col a b (p55184 a b) (p26682 a b) (p53853 a b)
theorem p55186 : (c4744 a b) = (c6685 a b) := tc_sym (p55185 a b)
theorem p55187 : (c6685 a b) = (c4744 a b) := tc_sym (p55186 a b)
theorem p55188 : (c6686 a b) = (c6709 a b) := tc_sym (p55177 a b)
theorem p55189 : (c6686 a b) * TCGen.eval a b TCGen.B = (c4993 a b) := tc_cong a b (p55188 a b) (p28719 a b) rfl
theorem p55190 : (c4993 a b) * TCGen.eval a b TCGen.b = (c6686 a b) := tc_inv a b (p55189 a b)
theorem p55191 : (c5037 a b) = (c9590 a b) := tc_sym (p55180 a b)
theorem p55192 : (c2165 a b) = (c9591 a b) := tc_col a b (p55191 a b) (p17165 a b) (p53689 a b)
theorem p55193 : (c9591 a b) = (c2165 a b) := tc_sym (p55192 a b)
theorem p55194 : (c4744 a b) = (c6685 a b) := tc_sym (p55187 a b)
theorem p55195 : (c4745 a b) = (c6684 a b) := tc_col a b (p55194 a b) (p16311 a b) (p26680 a b)
theorem p55196 : (c6684 a b) = (c4745 a b) := tc_sym (p55195 a b)
theorem p55197 : (c4744 a b) = (c6685 a b) := tc_sym (p55187 a b)
theorem p55198 : (c4744 a b) * TCGen.eval a b TCGen.B = (c6686 a b) := tc_cong a b (p55197 a b) (p26681 a b) rfl
theorem p55199 : (c6686 a b) * TCGen.eval a b TCGen.b = (c4744 a b) := tc_inv a b (p55198 a b)
theorem p55200 : (c2165 a b) = (c9591 a b) := tc_sym (p55193 a b)
theorem p55201 : (c2168 a b) = (c9592 a b) := tc_col a b (p55200 a b) (p6858 a b) (p53691 a b)
theorem p55202 : (c9592 a b) = (c2168 a b) := tc_sym (p55201 a b)
theorem p55203 : (c4745 a b) = (c6684 a b) := tc_sym (p55196 a b)
theorem p55204 : (c6210 a b) = (c6683 a b) := tc_col a b (p55203 a b) (p53631 a b) (p26678 a b)
theorem p55205 : (c6683 a b) = (c6210 a b) := tc_sym (p55204 a b)
theorem p55206 : (c2168 a b) = (c9592 a b) := tc_sym (p55202 a b)
theorem p55207 : (c4220 a b) = (c9593 a b) := tc_col a b (p55206 a b) (p26885 a b) (p53693 a b)
theorem p55208 : (c9593 a b) = (c4220 a b) := tc_sym (p55207 a b)
theorem p55209 : (c6210 a b) = (c6683 a b) := tc_sym (p55205 a b)
theorem p55210 : (c4067 a b) = (c8746 a b) := tc_col a b (p55209 a b) (p53627 a b) (p49305 a b)
theorem p55211 : (c8746 a b) = (c4067 a b) := tc_sym (p55210 a b)
theorem p55212 : (c6210 a b) = (c6683 a b) := tc_sym (p55205 a b)
theorem p55213 : (c9688 a b) = (c3864 a b) := tc_col a b (p55212 a b) (p54636 a b) (p48312 a b)
theorem p55214 : (c3864 a b) = (c9688 a b) := tc_sym (p55213 a b)
theorem p55215 : (c9688 a b) = (c3864 a b) := tc_sym (p55214 a b)
theorem p55216 : (c6210 a b) = (c6683 a b) := tc_sym (p55205 a b)
theorem p55217 : (c6209 a b) = (c6215 a b) := tc_col a b (p55216 a b) (p24661 a b) (p48315 a b)
theorem p55218 : (c6215 a b) = (c6209 a b) := tc_sym (p55217 a b)
theorem p55219 : (c4220 a b) = (c9593 a b) := tc_sym (p55208 a b)
theorem p55220 : (c4219 a b) = (c9594 a b) := tc_col a b (p55219 a b) (p14439 a b) (p53695 a b)
theorem p55221 : (c9594 a b) = (c4219 a b) := tc_sym (p55220 a b)
theorem p55222 : (c4067 a b) = (c8746 a b) := tc_sym (p55211 a b)
theorem p55223 : (c6335 a b) = (c9736 a b) := tc_col a b (p55222 a b) (p53646 a b) (p55161 a b)
theorem p55224 : (c9736 a b) = (c6335 a b) := tc_sym (p55223 a b)
theorem p55225 : (c4067 a b) = (c8746 a b) := tc_sym (p55211 a b)
theorem p55226 : (c4068 a b) = (c8747 a b) := tc_col a b (p55225 a b) (p13867 a b) (p46241 a b)
theorem p55227 : (c8747 a b) = (c4068 a b) := tc_sym (p55226 a b)
theorem p55231 : (c3864 a b) = (c9688 a b) := tc_sym (p55215 a b)
theorem p55232 : (c3864 a b) * TCGen.eval a b TCGen.a = (c6210 a b) := tc_cong a b (p55231 a b) (p54635 a b) rfl
theorem p55233 : (c6210 a b) * TCGen.eval a b TCGen.A = (c3864 a b) := tc_inv a b (p55232 a b)
theorem p55234 : (c3864 a b) = (c9688 a b) := tc_sym (p55215 a b)
theorem p55235 : (c4483 a b) = (c6335 a b) := tc_col a b (p55234 a b) (p46296 a b) (p54652 a b)
theorem p55236 : (c6335 a b) = (c4483 a b) := tc_sym (p55235 a b)
theorem p55237 : (c6209 a b) = (c6215 a b) := tc_sym (p55218 a b)
theorem p55238 : (c6377 a b) = (c6369 a b) := tc_col a b (p55237 a b) (p53816 a b) (p53832 a b)
theorem p55239 : (c6369 a b) = (c6377 a b) := tc_sym (p55238 a b)
theorem p55240 : (c6377 a b) = (c6369 a b) := tc_sym (p55239 a b)
theorem p55241 : (c6209 a b) = (c6215 a b) := tc_sym (p55218 a b)
theorem p55242 : (c6208 a b) = (c6214 a b) := tc_col a b (p55241 a b) (p24659 a b) (p24675 a b)
theorem p55243 : (c6214 a b) = (c6208 a b) := tc_sym (p55242 a b)
theorem p55244 : (c6209 a b) = (c6215 a b) := tc_sym (p55218 a b)
theorem p55245 : (c6209 a b) * TCGen.eval a b TCGen.B = (c6216 a b) := tc_cong a b (p55244 a b) (p24676 a b) rfl
theorem p55246 : (c6216 a b) * TCGen.eval a b TCGen.b = (c6209 a b) := tc_inv a b (p55245 a b)
theorem p55247 : (c4219 a b) = (c9594 a b) := tc_sym (p55221 a b)
theorem p55248 : (c4218 a b) = (c9595 a b) := tc_col a b (p55247 a b) (p14437 a b) (p53697 a b)
theorem p55249 : (c9595 a b) = (c4218 a b) := tc_sym (p55248 a b)
theorem p55250 : (c9736 a b) = (c4483 a b) := tc_trans (p55224 a b) (p55236 a b)
theorem p55251 : (c4483 a b) = (c9736 a b) := tc_sym (p55250 a b)
theorem p55252 : (c4482 a b) = (c9737 a b) := tc_col a b (p55251 a b) (p15287 a b) (p55163 a b)
theorem p55253 : (c9737 a b) = (c4482 a b) := tc_sym (p55252 a b)
theorem p55254 : (c4068 a b) = (c8747 a b) := tc_sym (p55227 a b)
theorem p55255 : (c4072 a b) = (c8748 a b) := tc_col a b (p55254 a b) (p49335 a b) (p46243 a b)
theorem p55256 : (c8748 a b) = (c4072 a b) := tc_sym (p55255 a b)
theorem p55257 : (c4483 a b) = (c6335 a b) := tc_sym (p55236 a b)
theorem p55258 : (c8669 a b) = (c4067 a b) := tc_col a b (p55257 a b) (p46298 a b) (p53645 a b)
theorem p55259 : (c4067 a b) = (c8669 a b) := tc_sym (p55258 a b)
theorem p55260 : (c8669 a b) = (c4067 a b) := tc_sym (p55259 a b)
theorem p55261 : (c4483 a b) = (c6335 a b) := tc_sym (p55236 a b)
theorem p55262 : (c4482 a b) = (c6336 a b) := tc_col a b (p55261 a b) (p15287 a b) (p25101 a b)
theorem p55263 : (c6336 a b) = (c4482 a b) := tc_sym (p55262 a b)
theorem p55264 : (c4483 a b) = (c6335 a b) := tc_sym (p55236 a b)
theorem p55265 : (c9004 a b) = (c6334 a b) := tc_col a b (p55264 a b) (p47929 a b) (p25100 a b)
theorem p55266 : (c6334 a b) = (c9004 a b) := tc_sym (p55265 a b)
theorem p55267 : (c9004 a b) = (c6334 a b) := tc_sym (p55266 a b)
theorem p55268 : (c6369 a b) = (c6377 a b) := tc_sym (p55240 a b)
theorem p55269 : (c5500 a b) = (c6207 a b) := tc_col a b (p55268 a b) (p25352 a b) (p25372 a b)
theorem p55270 : (c6207 a b) = (c5500 a b) := tc_sym (p55269 a b)
theorem p55271 : (c6369 a b) = (c6377 a b) := tc_sym (p55240 a b)
theorem p55272 : (c6369 a b) * TCGen.eval a b TCGen.A = (c6209 a b) := tc_cong a b (p55271 a b) (p53817 a b) rfl
theorem p55273 : (c6209 a b) * TCGen.eval a b TCGen.a = (c6369 a b) := tc_inv a b (p55272 a b)
theorem p55274 : (c6208 a b) * TCGen.eval a b TCGen.A = (c5500 a b) := tc_cong a b rfl (p24657 a b) (p55270 a b)
theorem p55275 : (c5500 a b) * TCGen.eval a b TCGen.a = (c6208 a b) := tc_inv a b (p55274 a b)
theorem p55276 : (c6208 a b) = (c6214 a b) := tc_sym (p55243 a b)
theorem p55277 : (c6208 a b) * TCGen.eval a b TCGen.B = (c6817 a b) := tc_cong a b (p55276 a b) (p28138 a b) rfl
theorem p55278 : (c6817 a b) * TCGen.eval a b TCGen.b = (c6208 a b) := tc_inv a b (p55277 a b)
theorem p55279 : (c4218 a b) = (c9595 a b) := tc_sym (p55249 a b)
theorem p55280 : (c4217 a b) = (c6466 a b) := tc_col a b (p55279 a b) (p14435 a b) (p53699 a b)
theorem p55281 : (c6466 a b) = (c4217 a b) := tc_sym (p55280 a b)
theorem p55282 : (c4482 a b) = (c9737 a b) := tc_sym (p55253 a b)
theorem p55283 : (c6339 a b) = (c9738 a b) := tc_col a b (p55282 a b) (p49316 a b) (p55165 a b)
theorem p55284 : (c9738 a b) = (c6339 a b) := tc_sym (p55283 a b)
theorem p55285 : (c4072 a b) = (c8748 a b) := tc_sym (p55256 a b)
theorem p55286 : (c4072 a b) * TCGen.eval a b TCGen.a = (c8749 a b) := tc_cong a b (p55285 a b) (p46245 a b) rfl
theorem p55288 : (c4067 a b) = (c8669 a b) := tc_sym (p55260 a b)
theorem p55289 : (c4067 a b) * TCGen.eval a b TCGen.a = (c4483 a b) := tc_cong a b (p55288 a b) (p46299 a b) rfl
theorem p55290 : (c4483 a b) * TCGen.eval a b TCGen.A = (c4067 a b) := tc_inv a b (p55289 a b)
theorem p55291 : (c4067 a b) = (c8669 a b) := tc_sym (p55260 a b)
theorem p55292 : (c4068 a b) = (c8671 a b) := tc_col a b (p55291 a b) (p13867 a b) (p49310 a b)
theorem p55293 : (c8671 a b) = (c4068 a b) := tc_sym (p55292 a b)
theorem p55297 : (c4482 a b) = (c6336 a b) := tc_sym (p55263 a b)
theorem p55298 : (c4979 a b) = (c6337 a b) := tc_col a b (p55297 a b) (p49313 a b) (p25103 a b)
theorem p55299 : (c6337 a b) = (c4979 a b) := tc_sym (p55298 a b)
theorem p55300 : (c6334 a b) = (c9004 a b) := tc_sym (p55267 a b)
theorem p55301 : (c6334 a b) * TCGen.eval a b TCGen.a = (c9003 a b) := tc_cong a b (p55300 a b) (p47927 a b) rfl
theorem p55303 : (c6334 a b) = (c9004 a b) := tc_sym (p55267 a b)
theorem p55304 : (c6334 a b) * TCGen.eval a b TCGen.b = (c4483 a b) := tc_cong a b (p55303 a b) (p47928 a b) rfl
theorem p55305 : (c4483 a b) * TCGen.eval a b TCGen.B = (c6334 a b) := tc_inv a b (p55304 a b)
theorem p55306 : (c6208 a b) * TCGen.eval a b TCGen.A = (c5500 a b) := tc_inv a b (p55275 a b)
theorem p55307 : (c5500 a b) = (c6207 a b) := tc_sym (p55270 a b)
theorem p55308 : (c5501 a b) = (c5495 a b) := tc_col a b (p55307 a b) (p21537 a b) (p24655 a b)
theorem p55309 : (c5495 a b) = (c5501 a b) := tc_sym (p55308 a b)
theorem p55310 : (c5501 a b) = (c5495 a b) := tc_sym (p55309 a b)
theorem p55311 : (c4217 a b) = (c6466 a b) := tc_sym (p55281 a b)
theorem p55312 : (c4217 a b) * TCGen.eval a b TCGen.a = (c6487 a b) := tc_cong a b (p55311 a b) (p51448 a b) rfl
theorem p55313 : (c6487 a b) * TCGen.eval a b TCGen.A = (c4217 a b) := tc_inv a b (p55312 a b)
theorem p55314 : (c4217 a b) = (c6466 a b) := tc_sym (p55281 a b)
theorem p55315 : (c4216 a b) = (c6465 a b) := tc_col a b (p55314 a b) (p14433 a b) (p25963 a b)
theorem p55316 : (c6465 a b) = (c4216 a b) := tc_sym (p55315 a b)
theorem p55317 : (c4217 a b) = (c6466 a b) := tc_sym (p55281 a b)
theorem p55318 : (c4217 a b) * TCGen.eval a b TCGen.B = (c3857 a b) := tc_cong a b (p55317 a b) (p25964 a b) rfl
theorem p55319 : (c3857 a b) * TCGen.eval a b TCGen.b = (c4217 a b) := tc_inv a b (p55318 a b)
theorem p55320 : (c6339 a b) = (c9738 a b) := tc_sym (p55284 a b)
theorem p55321 : (c6339 a b) * TCGen.eval a b TCGen.a = (c9739 a b) := tc_cong a b (p55320 a b) (p55167 a b) rfl
theorem p55323 : (c4068 a b) = (c8671 a b) := tc_sym (p55293 a b)
theorem p55324 : (c4072 a b) = (c8667 a b) := tc_col a b (p55323 a b) (p49335 a b) (p45238 a b)
theorem p55325 : (c8667 a b) = (c4072 a b) := tc_sym (p55324 a b)
theorem p55326 : (c4979 a b) = (c6337 a b) := tc_sym (p55299 a b)
theorem p55327 : (c5504 a b) = (c6047 a b) := tc_col a b (p55326 a b) (p37224 a b) (p25105 a b)
theorem p55328 : (c6047 a b) = (c5504 a b) := tc_sym (p55327 a b)
theorem p55332 : (c5495 a b) = (c5501 a b) := tc_sym (p55310 a b)
theorem p55333 : (c5559 a b) = (c5558 a b) := tc_col a b (p55332 a b) (p21746 a b) (p21742 a b)
theorem p55334 : (c5558 a b) = (c5559 a b) := tc_sym (p55333 a b)
theorem p55335 : (c5559 a b) = (c5558 a b) := tc_sym (p55334 a b)
theorem p55336 : (c5495 a b) = (c5501 a b) := tc_sym (p55310 a b)
theorem p55337 : (c5495 a b) * TCGen.eval a b TCGen.b = (c5500 a b) := tc_cong a b (p55336 a b) (p21538 a b) rfl
theorem p55338 : (c5500 a b) * TCGen.eval a b TCGen.B = (c5495 a b) := tc_inv a b (p55337 a b)
theorem p55339 : (c4216 a b) = (c6465 a b) := tc_sym (p55316 a b)
theorem p55340 : (c4216 a b) * TCGen.eval a b TCGen.A = (c6464 a b) := tc_cong a b (p55339 a b) (p25961 a b) rfl
theorem p55341 : (c6464 a b) * TCGen.eval a b TCGen.a = (c4216 a b) := tc_inv a b (p55340 a b)
theorem p55342 : (c4216 a b) = (c6465 a b) := tc_sym (p55316 a b)
theorem p55343 : (c3661 a b) = (c6576 a b) := tc_col a b (p55342 a b) (p31339 a b) (p26329 a b)
theorem p55344 : (c6576 a b) = (c3661 a b) := tc_sym (p55343 a b)
theorem p55345 : (c4216 a b) = (c6465 a b) := tc_sym (p55316 a b)
theorem p55346 : (c4216 a b) * TCGen.eval a b TCGen.B = (c6488 a b) := tc_cong a b (p55345 a b) (p26085 a b) rfl
theorem p55347 : (c6488 a b) * TCGen.eval a b TCGen.b = (c4216 a b) := tc_inv a b (p55346 a b)
theorem p55348 : (c4072 a b) = (c8667 a b) := tc_sym (p55325 a b)
theorem p55349 : (c4072 a b) * TCGen.eval a b TCGen.A = (c8666 a b) := tc_cong a b (p55348 a b) (p45228 a b) rfl
theorem p55354 : (c5504 a b) = (c6047 a b) := tc_sym (p55328 a b)
theorem p55355 : (c5503 a b) = (c5497 a b) := tc_col a b (p55354 a b) (p21544 a b) (p24225 a b)
theorem p55356 : (c5497 a b) = (c5503 a b) := tc_sym (p55355 a b)
theorem p55357 : (c5503 a b) = (c5497 a b) := tc_sym (p55356 a b)
theorem p55358 : (c5558 a b) = (c5559 a b) := tc_sym (p55335 a b)
theorem p55359 : (c5558 a b) * TCGen.eval a b TCGen.a = (c5495 a b) := tc_cong a b (p55358 a b) (p21745 a b) rfl
theorem p55360 : (c5495 a b) * TCGen.eval a b TCGen.A = (c5558 a b) := tc_inv a b (p55359 a b)
theorem p55361 : (c5558 a b) * TCGen.eval a b TCGen.A = (c5497 a b) := tc_cong a b rfl (p21740 a b) (p55357 a b)
theorem p55362 : (c5497 a b) * TCGen.eval a b TCGen.a = (c5558 a b) := tc_inv a b (p55361 a b)
theorem p55363 : (c5558 a b) = (c5559 a b) := tc_sym (p55335 a b)
theorem p55364 : (c5558 a b) * TCGen.eval a b TCGen.b = (c9645 a b) := tc_cong a b (p55363 a b) (p54231 a b) rfl
theorem p55365 : (c9645 a b) * TCGen.eval a b TCGen.B = (c5558 a b) := tc_inv a b (p55364 a b)
theorem p55366 : (c5558 a b) = (c5559 a b) := tc_sym (p55335 a b)
theorem p55367 : (c5558 a b) * TCGen.eval a b TCGen.B = (c6044 a b) := tc_cong a b (p55366 a b) (p24216 a b) rfl
theorem p55368 : (c6044 a b) * TCGen.eval a b TCGen.b = (c5558 a b) := tc_inv a b (p55367 a b)
theorem p55369 : (c3661 a b) = (c6576 a b) := tc_sym (p55344 a b)
theorem p55370 : (c3662 a b) = (c8180 a b) := tc_col a b (p55369 a b) (p12174 a b) (p41780 a b)
theorem p55371 : (c8180 a b) = (c3662 a b) := tc_sym (p55370 a b)
theorem p55372 : (c3661 a b) = (c6576 a b) := tc_sym (p55344 a b)
theorem p55373 : (c6851 a b) = (c6577 a b) := tc_col a b (p55372 a b) (p27518 a b) (p26331 a b)
theorem p55374 : (c6577 a b) = (c6851 a b) := tc_sym (p55373 a b)
theorem p55375 : (c6851 a b) = (c6577 a b) := tc_sym (p55374 a b)
theorem p55379 : (c5558 a b) * TCGen.eval a b TCGen.A = (c5497 a b) := tc_inv a b (p55362 a b)
theorem p55380 : (c5497 a b) = (c5503 a b) := tc_sym (p55357 a b)
theorem p55381 : (c5497 a b) * TCGen.eval a b TCGen.B = (c5504 a b) := tc_cong a b (p55380 a b) (p21543 a b) rfl
theorem p55382 : (c5504 a b) * TCGen.eval a b TCGen.b = (c5497 a b) := tc_inv a b (p55381 a b)
theorem p55383 : (c3662 a b) = (c8180 a b) := tc_sym (p55371 a b)
theorem p55384 : (c3672 a b) = (c8181 a b) := tc_col a b (p55383 a b) (p49332 a b) (p41782 a b)
theorem p55385 : (c8181 a b) = (c3672 a b) := tc_sym (p55384 a b)
theorem p55386 : (c6577 a b) = (c6851 a b) := tc_sym (p55375 a b)
theorem p55387 : (c6577 a b) * TCGen.eval a b TCGen.A = (c6852 a b) := tc_cong a b (p55386 a b) (p27520 a b) rfl
theorem p55388 : (c6852 a b) * TCGen.eval a b TCGen.a = (c6577 a b) := tc_inv a b (p55387 a b)
theorem p55389 : (c6577 a b) = (c6851 a b) := tc_sym (p55375 a b)
theorem p55390 : (c6577 a b) * TCGen.eval a b TCGen.B = (c3661 a b) := tc_cong a b (p55389 a b) (p27519 a b) rfl
theorem p55391 : (c3661 a b) * TCGen.eval a b TCGen.b = (c6577 a b) := tc_inv a b (p55390 a b)
theorem p55395 : (c3672 a b) = (c8181 a b) := tc_sym (p55385 a b)
theorem p55396 : (c3672 a b) * TCGen.eval a b TCGen.a = (c8182 a b) := tc_cong a b (p55395 a b) (p41784 a b) rfl
theorem p55397 : (c8182 a b) * TCGen.eval a b TCGen.A = (c3672 a b) := tc_inv a b (p55396 a b)
theorem p55398 : (c6742 a b) * TCGen.eval a b TCGen.a = (c9740 a b) := rfl
theorem p55399 : (c9740 a b) * TCGen.eval a b TCGen.A = (c6742 a b) := tc_inv a b (p55398 a b)
theorem p55400 : (c9740 a b) * TCGen.eval a b TCGen.b = (c6537 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p53710 a b)) (p54667 a b)) (p54820 a b)) (p54827 a b)) (p55398 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p2002 a b)) (p1865 a b)) (p2011 a b)) (p28360 a b)) (p4015 a b)) (p3850 a b)) (p4033 a b)) (p35676 a b)) (p15232 a b)) (p35811 a b)) rfl
theorem p55401 : (c6537 a b) * TCGen.eval a b TCGen.B = (c9740 a b) := tc_inv a b (p55400 a b)
theorem p55402 : (c4970 a b) * TCGen.eval a b TCGen.a = (c9692 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p53710 a b)) (p54667 a b)) (p27201 a b)) (p27178 a b)) (p17230 a b)) (p27165 a b)) (p44149 a b)) (p51940 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c627 a b)) (p2002 a b)) (p53373 a b)) (p13380 a b)) (p27196 a b)) (p27198 a b)) (p54982 a b)) (p55008 a b)) rfl
theorem p55403 : (c4970 a b) = (c9693 a b) := tc_col_i a b (p55402 a b) (p54676 a b) rfl
theorem p55404 : (c9693 a b) = (c4970 a b) := tc_sym (p55403 a b)
theorem p55405 : (c4970 a b) = (c9693 a b) := tc_sym (p55404 a b)
theorem p55406 : (c4970 a b) * TCGen.eval a b TCGen.a = (c9692 a b) := tc_cong a b (p55405 a b) (p54677 a b) rfl
theorem p55407 : (c9692 a b) * TCGen.eval a b TCGen.A = (c4970 a b) := tc_inv a b (p55406 a b)
theorem p55408 : (c4970 a b) = (c9693 a b) := tc_sym (p55404 a b)
theorem p55409 : (c4971 a b) = (c9694 a b) := tc_col a b (p55408 a b) (p16990 a b) (p54678 a b)
theorem p55410 : (c9694 a b) = (c4971 a b) := tc_sym (p55409 a b)
theorem p55411 : (c4971 a b) = (c9694 a b) := tc_sym (p55410 a b)
theorem p55412 : (c4601 a b) = (c9695 a b) := tc_col a b (p55411 a b) (p51927 a b) (p54680 a b)
theorem p55413 : (c9695 a b) = (c4601 a b) := tc_sym (p55412 a b)
theorem p55414 : (c4601 a b) = (c9695 a b) := tc_sym (p55413 a b)
theorem p55415 : (c4973 a b) = (c9696 a b) := tc_col a b (p55414 a b) (p51924 a b) (p54682 a b)
theorem p55416 : (c9696 a b) = (c4973 a b) := tc_sym (p55415 a b)
theorem p55417 : (c4973 a b) = (c9696 a b) := tc_sym (p55416 a b)
theorem p55418 : (c9485 a b) = (c9697 a b) := tc_col a b (p55417 a b) (p53046 a b) (p54684 a b)
theorem p55419 : (c9697 a b) = (c9485 a b) := tc_sym (p55418 a b)
theorem p55420 : (c9485 a b) = (c9697 a b) := tc_sym (p55419 a b)
theorem p55421 : (c9485 a b) * TCGen.eval a b TCGen.B = (c9668 a b) := tc_cong a b (p55420 a b) (p54686 a b) rfl
theorem p55422 : (c9668 a b) * TCGen.eval a b TCGen.b = (c9485 a b) := tc_inv a b (p55421 a b)
theorem p55423 : (c6551 a b) * TCGen.eval a b TCGen.a = (c9741 a b) := rfl
theorem p55424 : (c9741 a b) * TCGen.eval a b TCGen.A = (c6551 a b) := tc_inv a b (p55423 a b)
theorem p55425 : (c9741 a b) * TCGen.eval a b TCGen.b = (c7930 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c631 a b)) (p2663 a b)) (p2745 a b)) (p2749 a b)) (p21127 a b)) (p3299 a b)) (p21164 a b)) (p34062 a b)) (p34086 a b)) (p55423 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c631 a b)) (p2863 a b)) (p1873 a b)) (p11231 a b)) (p21675 a b)) (p26022 a b)) (p38102 a b)) rfl
theorem p55426 : (c7930 a b) * TCGen.eval a b TCGen.B = (c9741 a b) := tc_inv a b (p55425 a b)
theorem p55427 : (c2567 a b) * TCGen.eval a b TCGen.b = (c9742 a b) := rfl
theorem p55428 : (c9742 a b) * TCGen.eval a b TCGen.B = (c2567 a b) := tc_inv a b (p55427 a b)
theorem p55429 : (c9742 a b) * TCGen.eval a b TCGen.b = (c8697 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c632 a b)) (p20730 a b)) (p2582 a b)) (p44215 a b)) (p44225 a b)) (p55427 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c632 a b)) (p2184 a b)) (p14564 a b)) (p20775 a b)) (p51822 a b)) (p14681 a b)) (p51830 a b)) rfl
theorem p55430 : (c8697 a b) * TCGen.eval a b TCGen.B = (c9742 a b) := tc_inv a b (p55429 a b)
theorem p55431 : (c2567 a b) * TCGen.eval a b TCGen.B = (c9743 a b) := rfl
theorem p55432 : (c9743 a b) * TCGen.eval a b TCGen.b = (c2567 a b) := tc_inv a b (p55431 a b)
theorem p55433 : (c9743 a b) * TCGen.eval a b TCGen.B = (c8701 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c632 a b)) (p20730 a b)) (p2352 a b)) (p2570 a b)) (p44225 a b)) (p55431 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c632 a b)) (p1906 a b)) (p2329 a b)) (p20775 a b)) (p45612 a b)) (p45610 a b)) (p45608 a b)) rfl
theorem p55434 : (c8701 a b) * TCGen.eval a b TCGen.b = (c9743 a b) := tc_inv a b (p55433 a b)
theorem p55435 : (c9684 a b) * TCGen.eval a b TCGen.B = (c9515 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c632 a b)) (p20730 a b)) (p2582 a b)) (p36195 a b)) (p9867 a b)) (p8627 a b)) (p8629 a b)) (p54625 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c632 a b)) (p1906 a b)) (p20773 a b)) (p50931 a b)) (p41473 a b)) (p41487 a b)) (p51564 a b)) (p52887 a b)) (p52885 a b)) rfl
theorem p55436 : (c9515 a b) * TCGen.eval a b TCGen.b = (c9684 a b) := tc_inv a b (p55435 a b)
theorem p55437 : (c9389 a b) * TCGen.eval a b TCGen.b = (c5382 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c632 a b)) (p20730 a b)) (p2582 a b)) (p20976 a b)) (p43907 a b)) (p49158 a b)) (p49160 a b)) (p51540 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c632 a b)) (p2184 a b)) (p2186 a b)) (p2019 a b)) (p2068 a b)) (p2066 a b)) (p20659 a b)) (p20667 a b)) (p20669 a b)) rfl
theorem p55438 : (c5382 a b) * TCGen.eval a b TCGen.B = (c9389 a b) := tc_inv a b (p55437 a b)
theorem p55439 : (c8503 a b) * TCGen.eval a b TCGen.a = (c9744 a b) := rfl
theorem p55440 : (c9744 a b) * TCGen.eval a b TCGen.A = (c8503 a b) := tc_inv a b (p55439 a b)
theorem p55441 : (c9744 a b) * TCGen.eval a b TCGen.b = (c9745 a b) := rfl
theorem p55442 : (c9745 a b) * TCGen.eval a b TCGen.B = (c9744 a b) := tc_inv a b (p55441 a b)
theorem p55443 : (c9745 a b) * TCGen.eval a b TCGen.A = (c9746 a b) := rfl
theorem p55444 : (c9746 a b) * TCGen.eval a b TCGen.a = (c9745 a b) := tc_inv a b (p55443 a b)
theorem p55445 : (c9746 a b) * TCGen.eval a b TCGen.B = (c9747 a b) := rfl
theorem p55446 : (c9747 a b) * TCGen.eval a b TCGen.b = (c9746 a b) := tc_inv a b (p55445 a b)
theorem p55447 : (c9747 a b) * TCGen.eval a b TCGen.a = (c9748 a b) := rfl
theorem p55448 : (c9748 a b) * TCGen.eval a b TCGen.A = (c9747 a b) := tc_inv a b (p55447 a b)
theorem p55449 : (c9748 a b) * TCGen.eval a b TCGen.b = (c9749 a b) := rfl
theorem p55450 : (c9749 a b) * TCGen.eval a b TCGen.B = (c9748 a b) := tc_inv a b (p55449 a b)
theorem p55451 : (c9749 a b) * TCGen.eval a b TCGen.A = (c9103 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c632 a b)) (p20730 a b)) (p2582 a b)) (p20976 a b)) (p44218 a b)) (p55439 a b)) (p55441 a b)) (p55443 a b)) (p55445 a b)) (p55447 a b)) (p55449 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c632 a b)) (p1906 a b)) (p1908 a b)) (p1910 a b)) (p48889 a b)) (p48893 a b)) rfl
theorem p55452 : (c9103 a b) * TCGen.eval a b TCGen.a = (c9749 a b) := tc_inv a b (p55451 a b)
theorem p55453 : (c9158 a b) * TCGen.eval a b TCGen.a = (c9750 a b) := rfl
theorem p55455 : (c9750 a b) * TCGen.eval a b TCGen.B = (c9751 a b) := rfl
theorem p55456 : (c9751 a b) * TCGen.eval a b TCGen.b = (c9750 a b) := tc_inv a b (p55455 a b)
theorem p55457 : (c9751 a b) * TCGen.eval a b TCGen.a = (c9752 a b) := rfl
theorem p55458 : (c9752 a b) * TCGen.eval a b TCGen.A = (c9751 a b) := tc_inv a b (p55457 a b)
theorem p55459 : (c9752 a b) * TCGen.eval a b TCGen.a = (c8468 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1908 a b)) (p48914 a b)) (p50937 a b)) (p50933 a b)) (p55453 a b)) (p55455 a b)) (p55457 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p2329 a b)) (p20775 a b)) (p43798 a b)) (p43867 a b)) rfl
theorem p55460 : (c8468 a b) * TCGen.eval a b TCGen.A = (c9752 a b) := tc_inv a b (p55459 a b)
theorem p55461 : (c9406 a b) * TCGen.eval a b TCGen.b = (c3344 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1908 a b)) (p20757 a b)) (p2594 a b)) (p51688 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1907 a b)) (p2184 a b)) (p20753 a b)) (p20755 a b)) (p36105 a b)) (p10812 a b)) (p10810 a b)) rfl
theorem p55462 : (c9406 a b) = (c2636 a b) := tc_col_i a b (p55461 a b) (p39558 a b) rfl
theorem p55463 : (c2636 a b) = (c9406 a b) := tc_sym (p55462 a b)
theorem p55464 : (c9406 a b) = (c2636 a b) := tc_sym (p55463 a b)
theorem p55465 : (c2636 a b) = (c9406 a b) := tc_sym (p55464 a b)
theorem p55466 : (c2637 a b) = (c9408 a b) := tc_col a b (p55465 a b) (p8677 a b) (p51695 a b)
theorem p55467 : (c9408 a b) = (c2637 a b) := tc_sym (p55466 a b)
theorem p55468 : (c2636 a b) = (c9406 a b) := tc_sym (p55464 a b)
theorem p55469 : (c2636 a b) * TCGen.eval a b TCGen.A = (c889 a b) := tc_cong a b (p55468 a b) (p51689 a b) rfl
theorem p55470 : (c889 a b) * TCGen.eval a b TCGen.a = (c2636 a b) := tc_inv a b (p55469 a b)
theorem p55471 : (c2637 a b) = (c9408 a b) := tc_sym (p55467 a b)
theorem p55472 : (c2637 a b) * TCGen.eval a b TCGen.a = (c9409 a b) := tc_cong a b (p55471 a b) (p51697 a b) rfl
theorem p55473 : (c9409 a b) * TCGen.eval a b TCGen.A = (c2637 a b) := tc_inv a b (p55472 a b)
theorem p55474 : (c9472 a b) * TCGen.eval a b TCGen.a = (c5409 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1908 a b)) (p48914 a b)) (p21000 a b)) (p21002 a b)) (p21004 a b)) (p52590 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1907 a b)) (p1905 a b)) (p1796 a b)) (p2259 a b)) (p2352 a b)) (p2350 a b)) (p2348 a b)) (p20772 a b)) (p20984 a b)) rfl
theorem p55475 : (c9472 a b) = (c5410 a b) := tc_col_i a b (p55474 a b) (p20986 a b) rfl
theorem p55476 : (c5410 a b) = (c9472 a b) := tc_sym (p55475 a b)
theorem p55477 : (c9472 a b) = (c5410 a b) := tc_sym (p55476 a b)
theorem p55478 : (c5410 a b) = (c9472 a b) := tc_sym (p55477 a b)
theorem p55479 : (c5410 a b) * TCGen.eval a b TCGen.A = (c5414 a b) := tc_cong a b (p55478 a b) (p52591 a b) rfl
theorem p55480 : (c5414 a b) * TCGen.eval a b TCGen.a = (c5410 a b) := tc_inv a b (p55479 a b)
theorem p55481 : (c5410 a b) = (c9472 a b) := tc_sym (p55477 a b)
theorem p55482 : (c9612 a b) = (c9473 a b) := tc_col a b (p55481 a b) (p53869 a b) (p52592 a b)
theorem p55483 : (c9473 a b) = (c9612 a b) := tc_sym (p55482 a b)
theorem p55484 : (c9612 a b) = (c9473 a b) := tc_sym (p55483 a b)
theorem p55485 : (c5410 a b) = (c9472 a b) := tc_sym (p55477 a b)
theorem p55486 : (c5410 a b) * TCGen.eval a b TCGen.B = (c2727 a b) := tc_cong a b (p55485 a b) (p53080 a b) rfl
theorem p55487 : (c2727 a b) * TCGen.eval a b TCGen.b = (c5410 a b) := tc_inv a b (p55486 a b)
theorem p55488 : (c9473 a b) = (c9612 a b) := tc_sym (p55484 a b)
theorem p55489 : (c9473 a b) * TCGen.eval a b TCGen.A = (c9611 a b) := tc_cong a b (p55488 a b) (p53867 a b) rfl
theorem p55490 : (c9611 a b) * TCGen.eval a b TCGen.a = (c9473 a b) := tc_inv a b (p55489 a b)
theorem p55491 : (c9473 a b) = (c9612 a b) := tc_sym (p55484 a b)
theorem p55492 : (c9473 a b) * TCGen.eval a b TCGen.B = (c5410 a b) := tc_cong a b (p55491 a b) (p53868 a b) rfl
theorem p55493 : (c5410 a b) * TCGen.eval a b TCGen.b = (c9473 a b) := tc_inv a b (p55492 a b)
theorem p55494 : (c9441 a b) * TCGen.eval a b TCGen.a = (c793 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c633 a b)) (p1908 a b)) (p48914 a b)) (p21000 a b)) (p50931 a b)) (p7995 a b)) (p8042 a b)) (p45709 a b)) (p45631 a b)) (p43177 a b)) (p3916 a b)) (p4471 a b)) (p14576 a b)) (p43746 a b)) (p52170 a b)) (path_step a b (path_nil a b (c633 a b)) (p2329 a b)) rfl
theorem p55495 : (c9441 a b) = (c5405 a b) := tc_col_i a b (p55494 a b) (p20775 a b) rfl
theorem p55496 : (c5405 a b) = (c9441 a b) := tc_sym (p55495 a b)
theorem p55497 : (c9441 a b) = (c5405 a b) := tc_sym (p55496 a b)
theorem p55498 : (c5405 a b) = (c9441 a b) := tc_sym (p55497 a b)
theorem p55499 : (c8467 a b) = (c8460 a b) := tc_col a b (p55498 a b) (p43798 a b) (p52171 a b)
theorem p55500 : (c8460 a b) = (c8467 a b) := tc_sym (p55499 a b)
theorem p55501 : (c8467 a b) = (c8460 a b) := tc_sym (p55500 a b)
theorem p55502 : (c5405 a b) = (c9441 a b) := tc_sym (p55497 a b)
theorem p55503 : (c8703 a b) = (c9442 a b) := tc_col a b (p55502 a b) (p45612 a b) (p52172 a b)
theorem p55504 : (c9442 a b) = (c8703 a b) := tc_sym (p55503 a b)
theorem p55505 : (c5405 a b) = (c9441 a b) := tc_sym (p55497 a b)
theorem p55506 : (c4280 a b) = (c9448 a b) := tc_col a b (p55505 a b) (p51822 a b) (p52186 a b)
theorem p55507 : (c9448 a b) = (c4280 a b) := tc_sym (p55506 a b)
theorem p55508 : (c8460 a b) = (c8467 a b) := tc_sym (p55501 a b)
theorem p55509 : (c8460 a b) * TCGen.eval a b TCGen.a = (c5405 a b) := tc_cong a b (p55508 a b) (p43797 a b) rfl
theorem p55510 : (c5405 a b) * TCGen.eval a b TCGen.A = (c8460 a b) := tc_inv a b (p55509 a b)
theorem p55511 : (c8460 a b) = (c8467 a b) := tc_sym (p55501 a b)
theorem p55512 : (c8461 a b) = (c8468 a b) := tc_col a b (p55511 a b) (p43748 a b) (p43867 a b)
theorem p55513 : (c8468 a b) = (c8461 a b) := tc_sym (p55512 a b)
theorem p55517 : (c8703 a b) = (c9442 a b) := tc_sym (p55504 a b)
theorem p55518 : (c8702 a b) = (c9443 a b) := tc_col a b (p55517 a b) (p45610 a b) (p52174 a b)
theorem p55519 : (c9443 a b) = (c8702 a b) := tc_sym (p55518 a b)
theorem p55520 : (c4280 a b) = (c9448 a b) := tc_sym (p55507 a b)
theorem p55521 : (c4281 a b) = (c9449 a b) := tc_col a b (p55520 a b) (p14681 a b) (p52188 a b)
theorem p55522 : (c9449 a b) = (c4281 a b) := tc_sym (p55521 a b)
theorem p55523 : (c8461 a b) = (c8468 a b) := tc_sym (p55513 a b)
theorem p55524 : (c8461 a b) * TCGen.eval a b TCGen.A = (c9752 a b) := tc_cong a b (p55523 a b) (p55460 a b) rfl
theorem p55525 : (c9752 a b) * TCGen.eval a b TCGen.a = (c8461 a b) := tc_inv a b (p55524 a b)
theorem p55526 : (c8461 a b) = (c8468 a b) := tc_sym (p55513 a b)
theorem p55527 : (c7179 a b) = (c8465 a b) := tc_col a b (p55526 a b) (p43750 a b) (p43865 a b)
theorem p55528 : (c8465 a b) = (c7179 a b) := tc_sym (p55527 a b)
theorem p55529 : (c8702 a b) = (c9443 a b) := tc_sym (p55519 a b)
theorem p55530 : (c8702 a b) * TCGen.eval a b TCGen.a = (c9444 a b) := tc_cong a b (p55529 a b) (p52176 a b) rfl
theorem p55532 : (c4281 a b) = (c9449 a b) := tc_sym (p55522 a b)
theorem p55533 : (c4282 a b) = (c9450 a b) := tc_col a b (p55532 a b) (p14683 a b) (p52190 a b)
theorem p55534 : (c9450 a b) = (c4282 a b) := tc_sym (p55533 a b)
theorem p55535 : (c7179 a b) = (c8465 a b) := tc_sym (p55528 a b)
theorem p55536 : (c8589 a b) = (c7180 a b) := tc_col a b (p55535 a b) (p44969 a b) (p43792 a b)
theorem p55537 : (c7180 a b) = (c8589 a b) := tc_sym (p55536 a b)
theorem p55538 : (c8589 a b) = (c7180 a b) := tc_sym (p55537 a b)
theorem p55539 : (c4282 a b) = (c9450 a b) := tc_sym (p55534 a b)
theorem p55540 : (c8194 a b) = (c9451 a b) := tc_col a b (p55539 a b) (p41847 a b) (p52192 a b)
theorem p55541 : (c9451 a b) = (c8194 a b) := tc_sym (p55540 a b)
theorem p55542 : (c7180 a b) = (c8589 a b) := tc_sym (p55538 a b)
theorem p55543 : (c7180 a b) * TCGen.eval a b TCGen.a = (c7179 a b) := tc_cong a b (p55542 a b) (p44968 a b) rfl
theorem p55544 : (c7179 a b) * TCGen.eval a b TCGen.A = (c7180 a b) := tc_inv a b (p55543 a b)
theorem p55545 : (c7180 a b) = (c8589 a b) := tc_sym (p55538 a b)
theorem p55546 : (c7181 a b) = (c8594 a b) := tc_col a b (p55545 a b) (p30474 a b) (p44983 a b)
theorem p55547 : (c8594 a b) = (c7181 a b) := tc_sym (p55546 a b)
theorem p55548 : (c7180 a b) = (c8589 a b) := tc_sym (p55538 a b)
theorem p55549 : (c9245 a b) = (c8588 a b) := tc_col a b (p55548 a b) (p50300 a b) (p44967 a b)
theorem p55550 : (c8588 a b) = (c9245 a b) := tc_sym (p55549 a b)
theorem p55551 : (c9245 a b) = (c8588 a b) := tc_sym (p55550 a b)

end BurnsideFiniteness.B24
