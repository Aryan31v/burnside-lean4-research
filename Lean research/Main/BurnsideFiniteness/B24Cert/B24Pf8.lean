import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf7

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p26413 : (c3952 a b) = (c6517 a b) := tc_sym (p26409 a b)
theorem p26414 : (c3952 a b) * TCGen.eval a b TCGen.B = (c207 a b) := tc_cong a b (p26413 a b) (p26154 a b) rfl
theorem p26415 : (c207 a b) * TCGen.eval a b TCGen.b = (c3952 a b) := tc_inv a b (p26414 a b)
theorem p26416 : (c3953 a b) = (c6518 a b) := tc_sym (p26412 a b)
theorem p26417 : (c3954 a b) = (c6519 a b) := tc_col a b (p26416 a b) (p13054 a b) (p26157 a b)
theorem p26418 : (c6519 a b) = (c3954 a b) := tc_sym (p26417 a b)
theorem p26419 : (c3954 a b) = (c6519 a b) := tc_sym (p26418 a b)
theorem p26420 : (c6432 a b) = (c6428 a b) := tc_col a b (p26419 a b) (p25794 a b) (p26159 a b)
theorem p26421 : (c6428 a b) = (c6432 a b) := tc_sym (p26420 a b)
theorem p26422 : (c6432 a b) = (c6428 a b) := tc_sym (p26421 a b)
theorem p26423 : (c6428 a b) = (c6432 a b) := tc_sym (p26422 a b)
theorem p26424 : (c6427 a b) = (c6431 a b) := tc_col a b (p26423 a b) (p25782 a b) (p25792 a b)
theorem p26425 : (c6431 a b) = (c6427 a b) := tc_sym (p26424 a b)
theorem p26426 : (c6428 a b) = (c6432 a b) := tc_sym (p26422 a b)
theorem p26427 : (c6428 a b) * TCGen.eval a b TCGen.B = (c3954 a b) := tc_cong a b (p26426 a b) (p25793 a b) rfl
theorem p26428 : (c3954 a b) * TCGen.eval a b TCGen.b = (c6428 a b) := tc_inv a b (p26427 a b)
theorem p26429 : (c6427 a b) = (c6431 a b) := tc_sym (p26425 a b)
theorem p26430 : (c6427 a b) * TCGen.eval a b TCGen.b = (c6430 a b) := tc_cong a b (p26429 a b) (p25790 a b) rfl
theorem p26431 : (c6430 a b) * TCGen.eval a b TCGen.B = (c6427 a b) := tc_inv a b (p26430 a b)
theorem p26432 : (c3952 a b) * TCGen.eval a b TCGen.a = (c6596 a b) := rfl
theorem p26433 : (c6596 a b) * TCGen.eval a b TCGen.A = (c3952 a b) := tc_inv a b (p26432 a b)
theorem p26434 : (c6596 a b) * TCGen.eval a b TCGen.b = (c6597 a b) := rfl
theorem p26436 : (c6597 a b) * TCGen.eval a b TCGen.b = (c6598 a b) := rfl
theorem p26438 : (c6598 a b) * TCGen.eval a b TCGen.a = (c6580 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p536 a b)) (p26415 a b)) (p26432 a b)) (p26434 a b)) (p26436 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p25971 a b)) (p6354 a b)) (p25952 a b)) (p26133 a b)) (p26340 a b)) rfl
theorem p26440 : (c6596 a b) * TCGen.eval a b TCGen.B = (c6599 a b) := rfl
theorem p26442 : (c6599 a b) * TCGen.eval a b TCGen.B = (c6600 a b) := rfl
theorem p26444 : (c6600 a b) * TCGen.eval a b TCGen.a = (c6589 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p25954 a b)) (p13053 a b)) (p26432 a b)) (p26440 a b)) (p26442 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p533 a b)) (p25534 a b)) (p25952 a b)) (p26092 a b)) (p26363 a b)) rfl
theorem p26446 : (c6454 a b) * TCGen.eval a b TCGen.a = (c6601 a b) := rfl
theorem p26448 : (c6601 a b) * TCGen.eval a b TCGen.a = (c6602 a b) := rfl
theorem p26450 : (c6602 a b) * TCGen.eval a b TCGen.b = (c6603 a b) := rfl
theorem p26452 : (c6603 a b) * TCGen.eval a b TCGen.a = (c6604 a b) := rfl
theorem p26453 : (c6604 a b) * TCGen.eval a b TCGen.A = (c6603 a b) := tc_inv a b (p26452 a b)
theorem p26454 : (c6604 a b) * TCGen.eval a b TCGen.a = (c6605 a b) := rfl
theorem p26455 : (c6605 a b) * TCGen.eval a b TCGen.A = (c6604 a b) := tc_inv a b (p26454 a b)
theorem p26456 : (c6605 a b) * TCGen.eval a b TCGen.a = (c6606 a b) := rfl
theorem p26457 : (c6606 a b) * TCGen.eval a b TCGen.A = (c6605 a b) := tc_inv a b (p26456 a b)
theorem p26458 : (c6606 a b) * TCGen.eval a b TCGen.b = (c6607 a b) := rfl
theorem p26459 : (c6607 a b) * TCGen.eval a b TCGen.B = (c6606 a b) := tc_inv a b (p26458 a b)
theorem p26460 : (c6607 a b) * TCGen.eval a b TCGen.a = (c6544 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p26375 a b)) (p26067 a b)) (p25914 a b)) (p25912 a b)) (p26446 a b)) (p26448 a b)) (p26450 a b)) (p26452 a b)) (p26454 a b)) (p26456 a b)) (p26458 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p25971 a b)) (p6353 a b)) (p26248 a b)) rfl
theorem p26461 : (c6544 a b) * TCGen.eval a b TCGen.A = (c6607 a b) := tc_inv a b (p26460 a b)
theorem p26462 : (c6585 a b) * TCGen.eval a b TCGen.a = (c836 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p26375 a b)) (p26067 a b)) (p26069 a b)) (p26351 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p533 a b)) (p531 a b)) (p25546 a b)) (p25636 a b)) (p25747 a b)) (p25745 a b)) (p4337 a b)) (p2467 a b)) (p2465 a b)) (p2463 a b)) rfl
theorem p26464 : (c6590 a b) * TCGen.eval a b TCGen.A = (c6608 a b) := rfl
theorem p26465 : (c6608 a b) * TCGen.eval a b TCGen.a = (c6590 a b) := tc_inv a b (p26464 a b)
theorem p26466 : (c6591 a b) * TCGen.eval a b TCGen.b = (c6609 a b) := rfl
theorem p26468 : (c6609 a b) * TCGen.eval a b TCGen.A = (c6610 a b) := rfl
theorem p26469 : (c6610 a b) * TCGen.eval a b TCGen.a = (c6609 a b) := tc_inv a b (p26468 a b)
theorem p26470 : (c6609 a b) * TCGen.eval a b TCGen.a = (c6567 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p26375 a b)) (p26390 a b)) (p26464 a b)) (p26465 a b)) (p26392 a b)) (p26466 a b)) (p26468 a b)) (p26469 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p25954 a b)) (p26386 a b)) (p26208 a b)) (p26207 a b)) (p26388 a b)) rfl
theorem p26471 : (c6567 a b) * TCGen.eval a b TCGen.A = (c6609 a b) := tc_inv a b (p26470 a b)
theorem p26472 : (c6590 a b) * TCGen.eval a b TCGen.b = (c6611 a b) := rfl
theorem p26473 : (c6611 a b) * TCGen.eval a b TCGen.B = (c6590 a b) := tc_inv a b (p26472 a b)
theorem p26474 : (c6611 a b) * TCGen.eval a b TCGen.a = (c6612 a b) := rfl
theorem p26476 : (c6612 a b) * TCGen.eval a b TCGen.a = (c6613 a b) := rfl
theorem p26478 : (c6613 a b) * TCGen.eval a b TCGen.b = (c6614 a b) := rfl
theorem p26480 : (c6614 a b) * TCGen.eval a b TCGen.b = (c6615 a b) := rfl
theorem p26482 : (c6615 a b) * TCGen.eval a b TCGen.a = (c6616 a b) := rfl
theorem p26484 : (c6616 a b) * TCGen.eval a b TCGen.a = (c6617 a b) := rfl
theorem p26485 : (c6617 a b) * TCGen.eval a b TCGen.A = (c6616 a b) := tc_inv a b (p26484 a b)
theorem p26486 : (c6617 a b) * TCGen.eval a b TCGen.b = (c6618 a b) := rfl
theorem p26487 : (c6618 a b) * TCGen.eval a b TCGen.B = (c6617 a b) := tc_inv a b (p26486 a b)
theorem p26488 : (c6618 a b) * TCGen.eval a b TCGen.b = (c3439 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p26375 a b)) (p26390 a b)) (p26472 a b)) (p26474 a b)) (p26476 a b)) (p26478 a b)) (p26480 a b)) (p26482 a b)) (p26484 a b)) (p26486 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p25971 a b)) (p6354 a b)) (p25952 a b)) (p25796 a b)) rfl
theorem p26489 : (c3439 a b) * TCGen.eval a b TCGen.B = (c6618 a b) := tc_inv a b (p26488 a b)
theorem p26490 : (c5588 a b) * TCGen.eval a b TCGen.a = (c6619 a b) := rfl
theorem p26491 : (c6619 a b) * TCGen.eval a b TCGen.A = (c5588 a b) := tc_inv a b (p26490 a b)
theorem p26492 : (c6619 a b) * TCGen.eval a b TCGen.B = (c6620 a b) := rfl
theorem p26493 : (c6620 a b) * TCGen.eval a b TCGen.b = (c6619 a b) := tc_inv a b (p26492 a b)
theorem p26494 : (c6620 a b) * TCGen.eval a b TCGen.A = (c6621 a b) := rfl
theorem p26495 : (c6621 a b) * TCGen.eval a b TCGen.a = (c6620 a b) := tc_inv a b (p26494 a b)
theorem p26496 : (c6621 a b) * TCGen.eval a b TCGen.a = (c6595 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p26375 a b)) (p26171 a b)) (p26169 a b)) (p26168 a b)) (p26402 a b)) (p21838 a b)) (p21836 a b)) (p21835 a b)) (p26490 a b)) (p26492 a b)) (p26494 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p536 a b)) (p26404 a b)) rfl
theorem p26497 : (c6620 a b) = (c6595 a b) := tc_col a b rfl (p26495 a b) (p26496 a b)
theorem p26498 : (c6595 a b) = (c6620 a b) := tc_sym (p26497 a b)
theorem p26499 : (c6620 a b) = (c6595 a b) := tc_sym (p26498 a b)
theorem p26500 : (c6595 a b) = (c6620 a b) := tc_sym (p26499 a b)
theorem p26501 : (c6595 a b) * TCGen.eval a b TCGen.A = (c6621 a b) := tc_cong a b (p26500 a b) (p26494 a b) rfl
theorem p26503 : (c6595 a b) = (c6620 a b) := tc_sym (p26499 a b)
theorem p26504 : (c6595 a b) * TCGen.eval a b TCGen.b = (c6619 a b) := tc_cong a b (p26503 a b) (p26493 a b) rfl
theorem p26506 : (c6523 a b) * TCGen.eval a b TCGen.B = (c6622 a b) := rfl
theorem p26507 : (c6622 a b) * TCGen.eval a b TCGen.b = (c6523 a b) := tc_inv a b (p26506 a b)
theorem p26508 : (c6622 a b) * TCGen.eval a b TCGen.a = (c6623 a b) := rfl
theorem p26510 : (c6623 a b) * TCGen.eval a b TCGen.a = (c6624 a b) := rfl
theorem p26512 : (c6624 a b) * TCGen.eval a b TCGen.B = (c6625 a b) := rfl
theorem p26514 : (c6625 a b) * TCGen.eval a b TCGen.B = (c6626 a b) := rfl
theorem p26516 : (c6626 a b) * TCGen.eval a b TCGen.a = (c6627 a b) := rfl
theorem p26517 : (c6627 a b) * TCGen.eval a b TCGen.A = (c6626 a b) := tc_inv a b (p26516 a b)
theorem p26518 : (c6627 a b) * TCGen.eval a b TCGen.a = (c6628 a b) := rfl
theorem p26519 : (c6628 a b) * TCGen.eval a b TCGen.A = (c6627 a b) := tc_inv a b (p26518 a b)
theorem p26520 : (c6628 a b) * TCGen.eval a b TCGen.B = (c3440 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p26375 a b)) (p26171 a b)) (p26506 a b)) (p26508 a b)) (p26510 a b)) (p26512 a b)) (p26514 a b)) (p26516 a b)) (p26518 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p533 a b)) (p25534 a b)) (p25952 a b)) (p25796 a b)) (p11095 a b)) rfl
theorem p26521 : (c3440 a b) * TCGen.eval a b TCGen.b = (c6628 a b) := tc_inv a b (p26520 a b)
theorem p26522 : (c6619 a b) * TCGen.eval a b TCGen.a = (c6629 a b) := rfl
theorem p26524 : (c6629 a b) * TCGen.eval a b TCGen.b = (c6630 a b) := rfl
theorem p26526 : (c6630 a b) * TCGen.eval a b TCGen.A = (c6631 a b) := rfl
theorem p26528 : (c6631 a b) * TCGen.eval a b TCGen.b = (c6632 a b) := rfl
theorem p26530 : (c6632 a b) * TCGen.eval a b TCGen.a = (c6633 a b) := rfl
theorem p26531 : (c6633 a b) * TCGen.eval a b TCGen.A = (c6632 a b) := tc_inv a b (p26530 a b)
theorem p26532 : (c6633 a b) * TCGen.eval a b TCGen.b = (c6634 a b) := rfl
theorem p26533 : (c6634 a b) * TCGen.eval a b TCGen.B = (c6633 a b) := tc_inv a b (p26532 a b)
theorem p26534 : (c6634 a b) * TCGen.eval a b TCGen.A = (c6635 a b) := rfl
theorem p26535 : (c6635 a b) * TCGen.eval a b TCGen.a = (c6634 a b) := tc_inv a b (p26534 a b)
theorem p26536 : (c6635 a b) * TCGen.eval a b TCGen.b = (c6636 a b) := rfl
theorem p26537 : (c6636 a b) * TCGen.eval a b TCGen.B = (c6635 a b) := tc_inv a b (p26536 a b)
theorem p26538 : (c6636 a b) * TCGen.eval a b TCGen.a = (c6470 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p536 a b)) (p26404 a b)) (p26504 a b)) (p26522 a b)) (p26524 a b)) (p26526 a b)) (p26528 a b)) (p26530 a b)) (p26532 a b)) (p26534 a b)) (p26536 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p25971 a b)) (p26023 a b)) (p26031 a b)) rfl
theorem p26539 : (c6470 a b) * TCGen.eval a b TCGen.A = (c6636 a b) := tc_inv a b (p26538 a b)
theorem p26540 : (c6595 a b) * TCGen.eval a b TCGen.B = (c6637 a b) := rfl
theorem p26542 : (c6637 a b) * TCGen.eval a b TCGen.a = (c6638 a b) := rfl
theorem p26543 : (c6638 a b) * TCGen.eval a b TCGen.A = (c6637 a b) := tc_inv a b (p26542 a b)
theorem p26544 : (c6638 a b) * TCGen.eval a b TCGen.b = (c6639 a b) := rfl
theorem p26545 : (c6639 a b) * TCGen.eval a b TCGen.B = (c6638 a b) := tc_inv a b (p26544 a b)
theorem p26546 : (c6639 a b) * TCGen.eval a b TCGen.A = (c6640 a b) := rfl
theorem p26548 : (c6640 a b) * TCGen.eval a b TCGen.B = (c6641 a b) := rfl
theorem p26549 : (c6641 a b) * TCGen.eval a b TCGen.b = (c6640 a b) := tc_inv a b (p26548 a b)
theorem p26550 : (c6641 a b) * TCGen.eval a b TCGen.a = (c6642 a b) := rfl
theorem p26551 : (c6642 a b) * TCGen.eval a b TCGen.A = (c6641 a b) := tc_inv a b (p26550 a b)
theorem p26552 : (c6642 a b) * TCGen.eval a b TCGen.b = (c6643 a b) := rfl
theorem p26553 : (c6643 a b) * TCGen.eval a b TCGen.B = (c6642 a b) := tc_inv a b (p26552 a b)
theorem p26554 : (c6643 a b) * TCGen.eval a b TCGen.A = (c6644 a b) := rfl
theorem p26555 : (c6644 a b) * TCGen.eval a b TCGen.a = (c6643 a b) := tc_inv a b (p26554 a b)
theorem p26556 : (c6644 a b) * TCGen.eval a b TCGen.B = (c6487 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p534 a b)) (p536 a b)) (p26404 a b)) (p26540 a b)) (p26542 a b)) (p26544 a b)) (p26546 a b)) (p26548 a b)) (p26550 a b)) (p26552 a b)) (p26554 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c205 a b)) (p533 a b)) (p25946 a b)) (p25958 a b)) (p26083 a b)) rfl
theorem p26557 : (c6487 a b) * TCGen.eval a b TCGen.b = (c6644 a b) := tc_inv a b (p26556 a b)
theorem p26558 : (c6601 a b) * TCGen.eval a b TCGen.b = (c6645 a b) := rfl
theorem p26559 : (c6645 a b) * TCGen.eval a b TCGen.B = (c6601 a b) := tc_inv a b (p26558 a b)
theorem p26560 : (c6645 a b) * TCGen.eval a b TCGen.a = (c6646 a b) := rfl
theorem p26562 : (c6646 a b) * TCGen.eval a b TCGen.a = (c6647 a b) := rfl
theorem p26563 : (c6647 a b) * TCGen.eval a b TCGen.A = (c6646 a b) := tc_inv a b (p26562 a b)
theorem p26564 : (c6647 a b) * TCGen.eval a b TCGen.b = (c6530 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26067 a b)) (p25914 a b)) (p25912 a b)) (p26446 a b)) (p26558 a b)) (p26560 a b)) (p26562 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p25954 a b)) (p26386 a b)) (p26208 a b)) rfl
theorem p26565 : (c6530 a b) * TCGen.eval a b TCGen.B = (c6647 a b) := tc_inv a b (p26564 a b)
theorem p26566 : (c835 a b) * TCGen.eval a b TCGen.a = (c6648 a b) := rfl
theorem p26567 : (c6648 a b) * TCGen.eval a b TCGen.A = (c835 a b) := tc_inv a b (p26566 a b)
theorem p26568 : (c6648 a b) * TCGen.eval a b TCGen.a = (c6649 a b) := rfl
theorem p26569 : (c6649 a b) * TCGen.eval a b TCGen.A = (c6648 a b) := tc_inv a b (p26568 a b)
theorem p26570 : (c6649 a b) * TCGen.eval a b TCGen.B = (c6621 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26067 a b)) (p26069 a b)) (p26351 a b)) (p26462 a b)) (p2461 a b)) (p26566 a b)) (p26568 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p536 a b)) (p26404 a b)) (p26501 a b)) rfl
theorem p26571 : (c6621 a b) * TCGen.eval a b TCGen.b = (c6649 a b) := tc_inv a b (p26570 a b)
theorem p26572 : (c6611 a b) * TCGen.eval a b TCGen.A = (c6650 a b) := rfl
theorem p26573 : (c6650 a b) * TCGen.eval a b TCGen.a = (c6611 a b) := tc_inv a b (p26572 a b)
theorem p26574 : (c6650 a b) * TCGen.eval a b TCGen.a = (c6622 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26390 a b)) (p26464 a b)) (p26465 a b)) (p26472 a b)) (p26572 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26171 a b)) (p26169 a b)) (p26168 a b)) (p26506 a b)) rfl
theorem p26575 : (c6611 a b) = (c6622 a b) := tc_col a b rfl (p26573 a b) (p26574 a b)
theorem p26576 : (c6622 a b) = (c6611 a b) := tc_sym (p26575 a b)
theorem p26577 : (c6611 a b) = (c6622 a b) := tc_sym (p26576 a b)
theorem p26578 : (c6612 a b) = (c6623 a b) := tc_col a b (p26577 a b) (p26474 a b) (p26508 a b)
theorem p26579 : (c6623 a b) = (c6612 a b) := tc_sym (p26578 a b)
theorem p26580 : (c6611 a b) = (c6622 a b) := tc_sym (p26576 a b)
theorem p26581 : (c6611 a b) * TCGen.eval a b TCGen.b = (c6523 a b) := tc_cong a b (p26580 a b) (p26507 a b) rfl
theorem p26582 : (c6523 a b) * TCGen.eval a b TCGen.B = (c6611 a b) := tc_inv a b (p26581 a b)
theorem p26583 : (c6612 a b) = (c6623 a b) := tc_sym (p26579 a b)
theorem p26584 : (c6613 a b) = (c6624 a b) := tc_col a b (p26583 a b) (p26476 a b) (p26510 a b)
theorem p26585 : (c6624 a b) = (c6613 a b) := tc_sym (p26584 a b)
theorem p26586 : (c6613 a b) = (c6624 a b) := tc_sym (p26585 a b)
theorem p26587 : (c6613 a b) * TCGen.eval a b TCGen.B = (c6625 a b) := tc_cong a b (p26586 a b) (p26512 a b) rfl
theorem p26589 : (c6612 a b) * TCGen.eval a b TCGen.b = (c6651 a b) := rfl
theorem p26591 : (c6651 a b) * TCGen.eval a b TCGen.b = (c6652 a b) := rfl
theorem p26592 : (c6652 a b) * TCGen.eval a b TCGen.B = (c6651 a b) := tc_inv a b (p26591 a b)
theorem p26593 : (c6652 a b) * TCGen.eval a b TCGen.a = (c3966 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26390 a b)) (p26472 a b)) (p26474 a b)) (p26589 a b)) (p26591 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p25954 a b)) (p13053 a b)) (p13051 a b)) (p13082 a b)) (p13084 a b)) rfl
theorem p26594 : (c3966 a b) * TCGen.eval a b TCGen.A = (c6652 a b) := tc_inv a b (p26593 a b)
theorem p26595 : (c6612 a b) * TCGen.eval a b TCGen.B = (c6653 a b) := rfl
theorem p26597 : (c6653 a b) * TCGen.eval a b TCGen.B = (c3990 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26171 a b)) (p26582 a b)) (p26474 a b)) (p26595 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p536 a b)) (p26415 a b)) (p13051 a b)) (p13049 a b)) (p6952 a b)) (p13170 a b)) rfl
theorem p26598 : (c3990 a b) * TCGen.eval a b TCGen.b = (c6653 a b) := tc_inv a b (p26597 a b)
theorem p26599 : (c6467 a b) * TCGen.eval a b TCGen.a = (c6654 a b) := rfl
theorem p26600 : (c6654 a b) * TCGen.eval a b TCGen.A = (c6467 a b) := tc_inv a b (p26599 a b)
theorem p26601 : (c6654 a b) * TCGen.eval a b TCGen.a = (c6655 a b) := rfl
theorem p26602 : (c6655 a b) * TCGen.eval a b TCGen.A = (c6654 a b) := tc_inv a b (p26601 a b)
theorem p26603 : (c6655 a b) * TCGen.eval a b TCGen.B = (c6656 a b) := rfl
theorem p26604 : (c6656 a b) * TCGen.eval a b TCGen.b = (c6655 a b) := tc_inv a b (p26603 a b)
theorem p26605 : (c6656 a b) * TCGen.eval a b TCGen.a = (c6657 a b) := rfl
theorem p26606 : (c6657 a b) * TCGen.eval a b TCGen.A = (c6656 a b) := tc_inv a b (p26605 a b)
theorem p26607 : (c6657 a b) * TCGen.eval a b TCGen.a = (c6658 a b) := rfl
theorem p26608 : (c6658 a b) * TCGen.eval a b TCGen.A = (c6657 a b) := tc_inv a b (p26607 a b)
theorem p26609 : (c6658 a b) * TCGen.eval a b TCGen.a = (c6659 a b) := rfl
theorem p26610 : (c6659 a b) * TCGen.eval a b TCGen.A = (c6658 a b) := tc_inv a b (p26609 a b)
theorem p26611 : (c6659 a b) * TCGen.eval a b TCGen.B = (c6660 a b) := rfl
theorem p26612 : (c6660 a b) * TCGen.eval a b TCGen.b = (c6659 a b) := tc_inv a b (p26611 a b)
theorem p26613 : (c6660 a b) * TCGen.eval a b TCGen.a = (c6621 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26067 a b)) (p25915 a b)) (p25971 a b)) (p26023 a b)) (p26599 a b)) (p26601 a b)) (p26603 a b)) (p26605 a b)) (p26607 a b)) (p26609 a b)) (p26611 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p536 a b)) (p26404 a b)) (p26501 a b)) rfl
theorem p26614 : (c6621 a b) * TCGen.eval a b TCGen.A = (c6660 a b) := tc_inv a b (p26613 a b)
theorem p26615 : (c6455 a b) * TCGen.eval a b TCGen.A = (c6661 a b) := rfl
theorem p26616 : (c6661 a b) * TCGen.eval a b TCGen.a = (c6455 a b) := tc_inv a b (p26615 a b)
theorem p26617 : (c6454 a b) * TCGen.eval a b TCGen.b = (c6662 a b) := rfl
theorem p26619 : (c6662 a b) * TCGen.eval a b TCGen.A = (c6663 a b) := rfl
theorem p26620 : (c6663 a b) * TCGen.eval a b TCGen.a = (c6662 a b) := tc_inv a b (p26619 a b)
theorem p26621 : (c6662 a b) * TCGen.eval a b TCGen.a = (c6664 a b) := rfl
theorem p26623 : (c6664 a b) * TCGen.eval a b TCGen.b = (c6522 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26067 a b)) (p25914 a b)) (p26615 a b)) (p26616 a b)) (p25912 a b)) (p26617 a b)) (p26619 a b)) (p26620 a b)) (p26621 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26171 a b)) (p26169 a b)) (p26167 a b)) (p26166 a b)) rfl
theorem p26624 : (c6522 a b) * TCGen.eval a b TCGen.B = (c6664 a b) := tc_inv a b (p26623 a b)
theorem p26625 : (c6584 a b) * TCGen.eval a b TCGen.a = (c6665 a b) := rfl
theorem p26626 : (c6665 a b) * TCGen.eval a b TCGen.A = (c6584 a b) := tc_inv a b (p26625 a b)
theorem p26627 : (c6665 a b) * TCGen.eval a b TCGen.a = (c6666 a b) := rfl
theorem p26628 : (c6666 a b) * TCGen.eval a b TCGen.A = (c6665 a b) := tc_inv a b (p26627 a b)
theorem p26629 : (c6666 a b) * TCGen.eval a b TCGen.b = (c6667 a b) := rfl
theorem p26630 : (c6667 a b) * TCGen.eval a b TCGen.B = (c6666 a b) := tc_inv a b (p26629 a b)
theorem p26631 : (c6667 a b) * TCGen.eval a b TCGen.b = (c6668 a b) := rfl
theorem p26632 : (c6668 a b) * TCGen.eval a b TCGen.B = (c6667 a b) := tc_inv a b (p26631 a b)
theorem p26633 : (c6668 a b) * TCGen.eval a b TCGen.a = (c6669 a b) := rfl
theorem p26634 : (c6669 a b) * TCGen.eval a b TCGen.A = (c6668 a b) := tc_inv a b (p26633 a b)
theorem p26635 : (c6669 a b) * TCGen.eval a b TCGen.a = (c4863 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26067 a b)) (p25914 a b)) (p26350 a b)) (p26625 a b)) (p26627 a b)) (p26629 a b)) (p26631 a b)) (p26633 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p25954 a b)) (p13053 a b)) (p13051 a b)) (p21412 a b)) (p21417 a b)) (p16671 a b)) rfl
theorem p26636 : (c4863 a b) * TCGen.eval a b TCGen.A = (c6669 a b) := tc_inv a b (p26635 a b)
theorem p26637 : (c6585 a b) * TCGen.eval a b TCGen.B = (c6670 a b) := rfl
theorem p26638 : (c6670 a b) * TCGen.eval a b TCGen.b = (c6585 a b) := tc_inv a b (p26637 a b)
theorem p26639 : (c6670 a b) * TCGen.eval a b TCGen.A = (c6671 a b) := rfl
theorem p26640 : (c6671 a b) * TCGen.eval a b TCGen.a = (c6670 a b) := tc_inv a b (p26639 a b)
theorem p26641 : (c6670 a b) * TCGen.eval a b TCGen.a = (c6672 a b) := rfl
theorem p26642 : (c6672 a b) * TCGen.eval a b TCGen.A = (c6670 a b) := tc_inv a b (p26641 a b)
theorem p26643 : (c6672 a b) * TCGen.eval a b TCGen.B = (c6673 a b) := rfl
theorem p26644 : (c6673 a b) * TCGen.eval a b TCGen.b = (c6672 a b) := tc_inv a b (p26643 a b)
theorem p26645 : (c6673 a b) * TCGen.eval a b TCGen.A = (c6674 a b) := rfl
theorem p26646 : (c6674 a b) * TCGen.eval a b TCGen.a = (c6673 a b) := tc_inv a b (p26645 a b)
theorem p26647 : (c6674 a b) * TCGen.eval a b TCGen.a = (c6608 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26067 a b)) (p26069 a b)) (p26056 a b)) (p26055 a b)) (p26351 a b)) (p26637 a b)) (p26639 a b)) (p26640 a b)) (p26641 a b)) (p26643 a b)) (p26645 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26390 a b)) (p26464 a b)) rfl
theorem p26648 : (c6673 a b) = (c6608 a b) := tc_col a b rfl (p26646 a b) (p26647 a b)
theorem p26649 : (c6608 a b) = (c6673 a b) := tc_sym (p26648 a b)
theorem p26650 : (c6673 a b) = (c6608 a b) := tc_sym (p26649 a b)
theorem p26654 : (c6608 a b) = (c6673 a b) := tc_sym (p26650 a b)
theorem p26655 : (c6608 a b) * TCGen.eval a b TCGen.b = (c6672 a b) := tc_cong a b (p26654 a b) (p26644 a b) rfl
theorem p26656 : (c6672 a b) * TCGen.eval a b TCGen.B = (c6608 a b) := tc_inv a b (p26655 a b)
theorem p26657 : (c6587 a b) * TCGen.eval a b TCGen.a = (c6675 a b) := rfl
theorem p26659 : (c6675 a b) * TCGen.eval a b TCGen.a = (c6676 a b) := rfl
theorem p26660 : (c6676 a b) * TCGen.eval a b TCGen.A = (c6675 a b) := tc_inv a b (p26659 a b)
theorem p26661 : (c6676 a b) * TCGen.eval a b TCGen.B = (c6677 a b) := rfl
theorem p26662 : (c6677 a b) * TCGen.eval a b TCGen.b = (c6676 a b) := tc_inv a b (p26661 a b)
theorem p26663 : (c6677 a b) * TCGen.eval a b TCGen.B = (c6668 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26067 a b)) (p26069 a b)) (p26357 a b)) (p26657 a b)) (p26659 a b)) (p26661 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p536 a b)) (p26415 a b)) (p13051 a b)) (p21412 a b)) (p11501 a b)) (p21424 a b)) (p26636 a b)) (p26634 a b)) rfl
theorem p26664 : (c6668 a b) * TCGen.eval a b TCGen.b = (c6677 a b) := tc_inv a b (p26663 a b)
theorem p26665 : (c6591 a b) * TCGen.eval a b TCGen.B = (c6678 a b) := rfl
theorem p26667 : (c6678 a b) * TCGen.eval a b TCGen.a = (c6679 a b) := rfl
theorem p26668 : (c6679 a b) * TCGen.eval a b TCGen.A = (c6678 a b) := tc_inv a b (p26667 a b)
theorem p26669 : (c6679 a b) * TCGen.eval a b TCGen.b = (c6680 a b) := rfl
theorem p26670 : (c6680 a b) * TCGen.eval a b TCGen.B = (c6679 a b) := tc_inv a b (p26669 a b)
theorem p26671 : (c6680 a b) * TCGen.eval a b TCGen.a = (c6681 a b) := rfl
theorem p26673 : (c6681 a b) * TCGen.eval a b TCGen.B = (c6682 a b) := rfl
theorem p26675 : (c6682 a b) * TCGen.eval a b TCGen.a = (c6683 a b) := rfl
theorem p26677 : (c6683 a b) * TCGen.eval a b TCGen.b = (c6684 a b) := rfl
theorem p26678 : (c6684 a b) * TCGen.eval a b TCGen.B = (c6683 a b) := tc_inv a b (p26677 a b)
theorem p26679 : (c6684 a b) * TCGen.eval a b TCGen.a = (c6685 a b) := rfl
theorem p26680 : (c6685 a b) * TCGen.eval a b TCGen.A = (c6684 a b) := tc_inv a b (p26679 a b)
theorem p26681 : (c6685 a b) * TCGen.eval a b TCGen.B = (c6686 a b) := rfl
theorem p26682 : (c6686 a b) * TCGen.eval a b TCGen.b = (c6685 a b) := tc_inv a b (p26681 a b)
theorem p26683 : (c6686 a b) * TCGen.eval a b TCGen.a = (c6637 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26390 a b)) (p26392 a b)) (p26665 a b)) (p26667 a b)) (p26669 a b)) (p26671 a b)) (p26673 a b)) (p26675 a b)) (p26677 a b)) (p26679 a b)) (p26681 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p536 a b)) (p26404 a b)) (p26540 a b)) rfl
theorem p26684 : (c6637 a b) * TCGen.eval a b TCGen.A = (c6686 a b) := tc_inv a b (p26683 a b)
theorem p26685 : (c6672 a b) * TCGen.eval a b TCGen.a = (c6687 a b) := rfl
theorem p26686 : (c6687 a b) * TCGen.eval a b TCGen.A = (c6672 a b) := tc_inv a b (p26685 a b)
theorem p26687 : (c6687 a b) * TCGen.eval a b TCGen.b = (c6688 a b) := rfl
theorem p26688 : (c6688 a b) * TCGen.eval a b TCGen.B = (c6687 a b) := tc_inv a b (p26687 a b)
theorem p26689 : (c6688 a b) * TCGen.eval a b TCGen.A = (c6689 a b) := rfl
theorem p26690 : (c6689 a b) * TCGen.eval a b TCGen.a = (c6688 a b) := tc_inv a b (p26689 a b)
theorem p26691 : (c6689 a b) * TCGen.eval a b TCGen.b = (c3842 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26390 a b)) (p26464 a b)) (p26655 a b)) (p26685 a b)) (p26687 a b)) (p26689 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p25954 a b)) (p13054 a b)) (p13056 a b)) (p25857 a b)) (p25855 a b)) (p12688 a b)) (p12686 a b)) (p12684 a b)) rfl
theorem p26692 : (c3842 a b) * TCGen.eval a b TCGen.B = (c6689 a b) := tc_inv a b (p26691 a b)
theorem p26693 : (c6608 a b) * TCGen.eval a b TCGen.B = (c6690 a b) := rfl
theorem p26695 : (c6690 a b) * TCGen.eval a b TCGen.a = (c6691 a b) := rfl
theorem p26697 : (c6691 a b) * TCGen.eval a b TCGen.b = (c6692 a b) := rfl
theorem p26699 : (c6692 a b) * TCGen.eval a b TCGen.A = (c6693 a b) := rfl
theorem p26701 : (c6693 a b) * TCGen.eval a b TCGen.B = (c3835 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26390 a b)) (p26464 a b)) (p26693 a b)) (p26695 a b)) (p26697 a b)) (p26699 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p536 a b)) (p538 a b)) (p540 a b)) (p6815 a b)) (p6933 a b)) (p6968 a b)) (p17613 a b)) (p12668 a b)) rfl
theorem p26703 : (c5589 a b) * TCGen.eval a b TCGen.b = (c6694 a b) := rfl
theorem p26704 : (c6694 a b) * TCGen.eval a b TCGen.B = (c5589 a b) := tc_inv a b (p26703 a b)
theorem p26705 : (c6694 a b) * TCGen.eval a b TCGen.b = (c6695 a b) := rfl
theorem p26706 : (c6695 a b) * TCGen.eval a b TCGen.B = (c6694 a b) := tc_inv a b (p26705 a b)
theorem p26707 : (c6695 a b) * TCGen.eval a b TCGen.b = (c6696 a b) := rfl
theorem p26709 : (c6696 a b) * TCGen.eval a b TCGen.a = (c6697 a b) := rfl
theorem p26711 : (c6697 a b) * TCGen.eval a b TCGen.b = (c6698 a b) := rfl
theorem p26713 : (c6698 a b) * TCGen.eval a b TCGen.b = (c6637 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26390 a b)) (p26472 a b)) (p26581 a b)) (p26402 a b)) (p26703 a b)) (p26705 a b)) (p26707 a b)) (p26709 a b)) (p26711 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p25954 a b)) (p13053 a b)) (p26414 a b)) (p26404 a b)) (p26540 a b)) rfl
theorem p26714 : (c6637 a b) * TCGen.eval a b TCGen.B = (c6698 a b) := tc_inv a b (p26713 a b)
theorem p26715 : (c6678 a b) * TCGen.eval a b TCGen.B = (c6699 a b) := rfl
theorem p26716 : (c6699 a b) * TCGen.eval a b TCGen.b = (c6678 a b) := tc_inv a b (p26715 a b)
theorem p26717 : (c6699 a b) * TCGen.eval a b TCGen.B = (c6700 a b) := rfl
theorem p26718 : (c6700 a b) * TCGen.eval a b TCGen.b = (c6699 a b) := tc_inv a b (p26717 a b)
theorem p26719 : (c6700 a b) * TCGen.eval a b TCGen.a = (c6701 a b) := rfl
theorem p26720 : (c6701 a b) * TCGen.eval a b TCGen.A = (c6700 a b) := tc_inv a b (p26719 a b)
theorem p26721 : (c6701 a b) * TCGen.eval a b TCGen.B = (c6702 a b) := rfl
theorem p26722 : (c6702 a b) * TCGen.eval a b TCGen.b = (c6701 a b) := tc_inv a b (p26721 a b)
theorem p26723 : (c6702 a b) * TCGen.eval a b TCGen.B = (c6703 a b) := rfl
theorem p26724 : (c6703 a b) * TCGen.eval a b TCGen.b = (c6702 a b) := tc_inv a b (p26723 a b)
theorem p26725 : (c6703 a b) * TCGen.eval a b TCGen.B = (c6531 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p26375 a b)) (p26171 a b)) (p26582 a b)) (p26473 a b)) (p26392 a b)) (p26665 a b)) (p26715 a b)) (p26717 a b)) (p26719 a b)) (p26721 a b)) (p26723 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c206 a b)) (p536 a b)) (p26415 a b)) (p13052 a b)) (p26386 a b)) rfl
theorem p26726 : (c6531 a b) * TCGen.eval a b TCGen.b = (c6703 a b) := tc_inv a b (p26725 a b)
theorem p26727 : (c5588 a b) * TCGen.eval a b TCGen.B = (c6704 a b) := rfl
theorem p26728 : (c6704 a b) * TCGen.eval a b TCGen.b = (c5588 a b) := tc_inv a b (p26727 a b)
theorem p26730 : (c6567 a b) * TCGen.eval a b TCGen.B = (c6705 a b) := rfl
theorem p26731 : (c6705 a b) * TCGen.eval a b TCGen.b = (c6567 a b) := tc_inv a b (p26730 a b)
theorem p26733 : (c6609 a b) * TCGen.eval a b TCGen.b = (c6706 a b) := rfl
theorem p26734 : (c6706 a b) * TCGen.eval a b TCGen.B = (c6609 a b) := tc_inv a b (p26733 a b)
theorem p26736 : (c6619 a b) * TCGen.eval a b TCGen.b = (c6707 a b) := rfl
theorem p26739 : (c207 a b) = (c5038 a b) := tc_rel a b [TCGen.a, TCGen.a, TCGen.a, TCGen.a] [TCGen.a] (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6850 a b)) (p17164 a b)) (p17166 a b)) rfl
theorem p26740 : (c5038 a b) = (c207 a b) := tc_sym (p26739 a b)
theorem p26741 : (c207 a b) = (c5038 a b) := tc_sym (p26740 a b)
theorem p26742 : (c6595 a b) = (c5037 a b) := tc_col a b (p26741 a b) (p26404 a b) (p17167 a b)
theorem p26743 : (c5037 a b) = (c6595 a b) := tc_sym (p26742 a b)
theorem p26744 : (c6595 a b) = (c5037 a b) := tc_sym (p26743 a b)
theorem p26745 : (c207 a b) = (c5038 a b) := tc_sym (p26740 a b)
theorem p26746 : (c3952 a b) = (c5039 a b) := tc_col a b (p26745 a b) (p26415 a b) (p17168 a b)
theorem p26747 : (c5039 a b) = (c3952 a b) := tc_sym (p26746 a b)
theorem p26748 : (c5037 a b) = (c6595 a b) := tc_sym (p26744 a b)
theorem p26749 : (c5037 a b) * TCGen.eval a b TCGen.a = (c207 a b) := tc_cong a b (p26748 a b) (p26405 a b) rfl
theorem p26750 : (c207 a b) * TCGen.eval a b TCGen.A = (c5037 a b) := tc_inv a b (p26749 a b)
theorem p26751 : (c5037 a b) = (c6595 a b) := tc_sym (p26744 a b)
theorem p26752 : (c2165 a b) = (c6621 a b) := tc_col a b (p26751 a b) (p17165 a b) (p26501 a b)
theorem p26753 : (c6621 a b) = (c2165 a b) := tc_sym (p26752 a b)
theorem p26754 : (c5037 a b) = (c6595 a b) := tc_sym (p26744 a b)
theorem p26755 : (c5059 a b) = (c6619 a b) := tc_col a b (p26754 a b) (p17228 a b) (p26504 a b)
theorem p26756 : (c6619 a b) = (c5059 a b) := tc_sym (p26755 a b)
theorem p26757 : (c5037 a b) = (c6595 a b) := tc_sym (p26744 a b)
theorem p26758 : (c5037 a b) * TCGen.eval a b TCGen.B = (c6637 a b) := tc_cong a b (p26757 a b) (p26540 a b) rfl
theorem p26759 : (c6637 a b) * TCGen.eval a b TCGen.b = (c5037 a b) := tc_inv a b (p26758 a b)
theorem p26760 : (c3952 a b) = (c5039 a b) := tc_sym (p26747 a b)
theorem p26761 : (c6596 a b) = (c3556 a b) := tc_col a b (p26760 a b) (p26432 a b) (p21427 a b)
theorem p26762 : (c3556 a b) = (c6596 a b) := tc_sym (p26761 a b)
theorem p26763 : (c6596 a b) = (c3556 a b) := tc_sym (p26762 a b)
theorem p26764 : (c2165 a b) = (c6621 a b) := tc_sym (p26753 a b)
theorem p26765 : (c208 a b) = (c6660 a b) := tc_col a b (p26764 a b) (p6851 a b) (p26614 a b)
theorem p26766 : (c6660 a b) = (c208 a b) := tc_sym (p26765 a b)
theorem p26767 : (c2165 a b) = (c6621 a b) := tc_sym (p26753 a b)
theorem p26768 : (c2166 a b) = (c6649 a b) := tc_col a b (p26767 a b) (p6852 a b) (p26571 a b)
theorem p26769 : (c6649 a b) = (c2166 a b) := tc_sym (p26768 a b)
theorem p26770 : (c5059 a b) = (c6619 a b) := tc_sym (p26756 a b)
theorem p26771 : (c5060 a b) = (c6629 a b) := tc_col a b (p26770 a b) (p17230 a b) (p26522 a b)
theorem p26772 : (c6629 a b) = (c5060 a b) := tc_sym (p26771 a b)
theorem p26773 : (c5059 a b) = (c6619 a b) := tc_sym (p26756 a b)
theorem p26774 : (c5059 a b) * TCGen.eval a b TCGen.A = (c5588 a b) := tc_cong a b (p26773 a b) (p26491 a b) rfl
theorem p26775 : (c5588 a b) * TCGen.eval a b TCGen.a = (c5059 a b) := tc_inv a b (p26774 a b)
theorem p26776 : (c5059 a b) = (c6619 a b) := tc_sym (p26756 a b)
theorem p26777 : (c5059 a b) * TCGen.eval a b TCGen.b = (c6707 a b) := tc_cong a b (p26776 a b) (p26736 a b) rfl
theorem p26778 : (c6707 a b) * TCGen.eval a b TCGen.B = (c5059 a b) := tc_inv a b (p26777 a b)
theorem p26779 : (c3556 a b) = (c6596 a b) := tc_sym (p26763 a b)
theorem p26780 : (c3556 a b) * TCGen.eval a b TCGen.A = (c3952 a b) := tc_cong a b (p26779 a b) (p26433 a b) rfl
theorem p26781 : (c3952 a b) * TCGen.eval a b TCGen.a = (c3556 a b) := tc_inv a b (p26780 a b)
theorem p26782 : (c3556 a b) = (c6596 a b) := tc_sym (p26763 a b)
theorem p26783 : (c3555 a b) = (c6597 a b) := tc_col a b (p26782 a b) (p11498 a b) (p26434 a b)
theorem p26784 : (c6597 a b) = (c3555 a b) := tc_sym (p26783 a b)
theorem p26785 : (c3556 a b) = (c6596 a b) := tc_sym (p26763 a b)
theorem p26786 : (c3556 a b) * TCGen.eval a b TCGen.B = (c6599 a b) := tc_cong a b (p26785 a b) (p26440 a b) rfl
theorem p26787 : (c6599 a b) * TCGen.eval a b TCGen.b = (c3556 a b) := tc_inv a b (p26786 a b)
theorem p26788 : (c208 a b) = (c6660 a b) := tc_sym (p26766 a b)
theorem p26789 : (c1999 a b) = (c6659 a b) := tc_col a b (p26788 a b) (p6195 a b) (p26612 a b)
theorem p26790 : (c6659 a b) = (c1999 a b) := tc_sym (p26789 a b)
theorem p26791 : (c2166 a b) = (c6649 a b) := tc_sym (p26769 a b)
theorem p26792 : (c5075 a b) = (c6648 a b) := tc_col a b (p26791 a b) (p17316 a b) (p26569 a b)
theorem p26793 : (c6648 a b) = (c5075 a b) := tc_sym (p26792 a b)
theorem p26794 : (c5060 a b) = (c6629 a b) := tc_sym (p26772 a b)
theorem p26795 : (c5629 a b) = (c6630 a b) := tc_col a b (p26794 a b) (p21969 a b) (p26524 a b)
theorem p26796 : (c6630 a b) = (c5629 a b) := tc_sym (p26795 a b)
theorem p26797 : (c3555 a b) = (c6597 a b) := tc_sym (p26784 a b)
theorem p26798 : (c3555 a b) * TCGen.eval a b TCGen.b = (c6598 a b) := tc_cong a b (p26797 a b) (p26436 a b) rfl
theorem p26799 : (c6598 a b) * TCGen.eval a b TCGen.B = (c3555 a b) := tc_inv a b (p26798 a b)
theorem p26800 : (c1999 a b) = (c6659 a b) := tc_sym (p26790 a b)
theorem p26801 : (c2145 a b) = (c6658 a b) := tc_col a b (p26800 a b) (p6744 a b) (p26610 a b)
theorem p26802 : (c6658 a b) = (c2145 a b) := tc_sym (p26801 a b)
theorem p26803 : (c5075 a b) = (c6648 a b) := tc_sym (p26793 a b)
theorem p26804 : (c5075 a b) * TCGen.eval a b TCGen.A = (c835 a b) := tc_cong a b (p26803 a b) (p26567 a b) rfl
theorem p26805 : (c835 a b) * TCGen.eval a b TCGen.a = (c5075 a b) := tc_inv a b (p26804 a b)
theorem p26806 : (c5629 a b) = (c6630 a b) := tc_sym (p26796 a b)
theorem p26807 : (c5629 a b) * TCGen.eval a b TCGen.A = (c6631 a b) := tc_cong a b (p26806 a b) (p26526 a b) rfl
theorem p26808 : (c6631 a b) * TCGen.eval a b TCGen.a = (c5629 a b) := tc_inv a b (p26807 a b)
theorem p26809 : (c2145 a b) = (c6658 a b) := tc_sym (p26802 a b)
theorem p26810 : (c2184 a b) = (c6657 a b) := tc_col a b (p26809 a b) (p6903 a b) (p26608 a b)
theorem p26811 : (c6657 a b) = (c2184 a b) := tc_sym (p26810 a b)
theorem p26812 : (c2184 a b) = (c6657 a b) := tc_sym (p26811 a b)
theorem p26813 : (c2233 a b) = (c6656 a b) := tc_col a b (p26812 a b) (p7080 a b) (p26606 a b)
theorem p26814 : (c6656 a b) = (c2233 a b) := tc_sym (p26813 a b)
theorem p26815 : (c2233 a b) = (c6656 a b) := tc_sym (p26814 a b)
theorem p26816 : (c2233 a b) * TCGen.eval a b TCGen.b = (c6655 a b) := tc_cong a b (p26815 a b) (p26604 a b) rfl
theorem p26818 : (c2186 a b) * TCGen.eval a b TCGen.b = (c6567 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6195 a b)) (p6799 a b)) (p1830 a b)) (p17683 a b)) (p5914 a b)) (p17745 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p537 a b)) (p25954 a b)) (p26386 a b)) (p26388 a b)) rfl
theorem p26819 : (c2186 a b) = (c6705 a b) := tc_col_i a b (p26818 a b) (p26730 a b) rfl
theorem p26820 : (c6705 a b) = (c2186 a b) := tc_sym (p26819 a b)
theorem p26821 : (c2186 a b) = (c6705 a b) := tc_sym (p26820 a b)
theorem p26822 : (c2186 a b) * TCGen.eval a b TCGen.b = (c6567 a b) := tc_cong a b (p26821 a b) (p26731 a b) rfl
theorem p26823 : (c6567 a b) * TCGen.eval a b TCGen.B = (c2186 a b) := tc_inv a b (p26822 a b)
theorem p26824 : (c2186 a b) * TCGen.eval a b TCGen.B = (c6703 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p540 a b)) (p6811 a b)) (p1830 a b)) (p17643 a b)) (p5917 a b)) (p17745 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p26415 a b)) (p13052 a b)) (p26386 a b)) (p26726 a b)) rfl
theorem p26825 : (c2186 a b) = (c6702 a b) := tc_col_i a b (p26824 a b) (p26724 a b) rfl
theorem p26826 : (c6702 a b) = (c2186 a b) := tc_sym (p26825 a b)
theorem p26827 : (c2186 a b) = (c6702 a b) := tc_sym (p26826 a b)
theorem p26828 : (c6567 a b) = (c6701 a b) := tc_col a b (p26827 a b) (p26822 a b) (p26722 a b)
theorem p26829 : (c6701 a b) = (c6567 a b) := tc_sym (p26828 a b)
theorem p26830 : (c2186 a b) = (c6702 a b) := tc_sym (p26826 a b)
theorem p26831 : (c2186 a b) * TCGen.eval a b TCGen.B = (c6703 a b) := tc_cong a b (p26830 a b) (p26723 a b) rfl
theorem p26832 : (c6703 a b) * TCGen.eval a b TCGen.b = (c2186 a b) := tc_inv a b (p26831 a b)
theorem p26833 : (c6567 a b) = (c6701 a b) := tc_sym (p26829 a b)
theorem p26834 : (c6609 a b) = (c6700 a b) := tc_col a b (p26833 a b) (p26471 a b) (p26720 a b)
theorem p26835 : (c6700 a b) = (c6609 a b) := tc_sym (p26834 a b)
theorem p26836 : (c6609 a b) = (c6700 a b) := tc_sym (p26835 a b)
theorem p26837 : (c6706 a b) = (c6699 a b) := tc_col a b (p26836 a b) (p26733 a b) (p26718 a b)
theorem p26838 : (c6699 a b) = (c6706 a b) := tc_sym (p26837 a b)
theorem p26839 : (c6706 a b) = (c6699 a b) := tc_sym (p26838 a b)
theorem p26840 : (c6699 a b) = (c6706 a b) := tc_sym (p26839 a b)
theorem p26841 : (c6699 a b) * TCGen.eval a b TCGen.B = (c6609 a b) := tc_cong a b (p26840 a b) (p26734 a b) rfl
theorem p26842 : (c6609 a b) * TCGen.eval a b TCGen.b = (c6699 a b) := tc_inv a b (p26841 a b)
theorem p26843 : (c6638 a b) * TCGen.eval a b TCGen.a = (c6708 a b) := rfl
theorem p26844 : (c6708 a b) * TCGen.eval a b TCGen.A = (c6638 a b) := tc_inv a b (p26843 a b)
theorem p26845 : (c6708 a b) * TCGen.eval a b TCGen.a = (c6709 a b) := rfl
theorem p26846 : (c6709 a b) * TCGen.eval a b TCGen.A = (c6708 a b) := tc_inv a b (p26845 a b)
theorem p26847 : (c6709 a b) * TCGen.eval a b TCGen.B = (c6710 a b) := rfl
theorem p26848 : (c6710 a b) * TCGen.eval a b TCGen.b = (c6709 a b) := tc_inv a b (p26847 a b)
theorem p26849 : (c6710 a b) * TCGen.eval a b TCGen.a = (c6711 a b) := rfl
theorem p26850 : (c6711 a b) * TCGen.eval a b TCGen.A = (c6710 a b) := tc_inv a b (p26849 a b)
theorem p26851 : (c6711 a b) * TCGen.eval a b TCGen.a = (c3554 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6850 a b)) (p17164 a b)) (p26758 a b)) (p26542 a b)) (p26843 a b)) (p26845 a b)) (p26847 a b)) (p26849 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p26415 a b)) (p13051 a b)) (p21412 a b)) (p11500 a b)) (p11498 a b)) (p11496 a b)) rfl
theorem p26852 : (c3554 a b) * TCGen.eval a b TCGen.A = (c6711 a b) := tc_inv a b (p26851 a b)
theorem p26853 : (c4421 a b) * TCGen.eval a b TCGen.b = (c6712 a b) := rfl
theorem p26854 : (c6712 a b) * TCGen.eval a b TCGen.B = (c4421 a b) := tc_inv a b (p26853 a b)
theorem p26855 : (c6712 a b) * TCGen.eval a b TCGen.a = (c6713 a b) := rfl
theorem p26856 : (c6713 a b) * TCGen.eval a b TCGen.A = (c6712 a b) := tc_inv a b (p26855 a b)
theorem p26857 : (c6713 a b) * TCGen.eval a b TCGen.a = (c6714 a b) := rfl
theorem p26858 : (c6714 a b) * TCGen.eval a b TCGen.A = (c6713 a b) := tc_inv a b (p26857 a b)
theorem p26859 : (c6714 a b) * TCGen.eval a b TCGen.b = (c6647 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6850 a b)) (p6852 a b)) (p6854 a b)) (p8021 a b)) (p12863 a b)) (p19690 a b)) (p26853 a b)) (p26855 a b)) (p26857 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p537 a b)) (p25954 a b)) (p26386 a b)) (p26208 a b)) (p26565 a b)) rfl
theorem p26860 : (c6647 a b) * TCGen.eval a b TCGen.B = (c6714 a b) := tc_inv a b (p26859 a b)
theorem p26861 : (c4252 a b) * TCGen.eval a b TCGen.A = (c6715 a b) := rfl
theorem p26862 : (c6715 a b) * TCGen.eval a b TCGen.a = (c4252 a b) := tc_inv a b (p26861 a b)
theorem p26863 : (c6715 a b) * TCGen.eval a b TCGen.a = (c4768 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6850 a b)) (p6858 a b)) (p19687 a b)) (p19688 a b)) (p19684 a b)) (p14605 a b)) (p26861 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6195 a b)) (p6744 a b)) (p6903 a b)) (p6904 a b)) (p6742 a b)) (p16368 a b)) rfl
theorem p26864 : (c4252 a b) = (c4768 a b) := tc_col a b rfl (p26862 a b) (p26863 a b)
theorem p26865 : (c4768 a b) = (c4252 a b) := tc_sym (p26864 a b)
theorem p26866 : (c4252 a b) = (c4768 a b) := tc_sym (p26865 a b)
theorem p26867 : (c4253 a b) = (c2144 a b) := tc_col a b (p26866 a b) (p14607 a b) (p16367 a b)
theorem p26868 : (c2144 a b) = (c4253 a b) := tc_sym (p26867 a b)
theorem p26869 : (c4253 a b) = (c2144 a b) := tc_sym (p26868 a b)
theorem p26870 : (c4252 a b) = (c4768 a b) := tc_sym (p26865 a b)
theorem p26871 : (c4251 a b) = (c4220 a b) := tc_col a b (p26870 a b) (p14606 a b) (p22980 a b)
theorem p26872 : (c4220 a b) = (c4251 a b) := tc_sym (p26871 a b)
theorem p26873 : (c4251 a b) = (c4220 a b) := tc_sym (p26872 a b)
theorem p26874 : (c2144 a b) = (c4253 a b) := tc_sym (p26869 a b)
theorem p26875 : (c2143 a b) = (c4254 a b) := tc_col a b (p26874 a b) (p6740 a b) (p14609 a b)
theorem p26876 : (c4254 a b) = (c2143 a b) := tc_sym (p26875 a b)
theorem p26877 : (c2144 a b) = (c4253 a b) := tc_sym (p26869 a b)
theorem p26878 : (c2144 a b) * TCGen.eval a b TCGen.A = (c4252 a b) := tc_cong a b (p26877 a b) (p14608 a b) rfl
theorem p26879 : (c4252 a b) * TCGen.eval a b TCGen.a = (c2144 a b) := tc_inv a b (p26878 a b)
theorem p26880 : (c4220 a b) = (c4251 a b) := tc_sym (p26873 a b)
theorem p26881 : (c4167 a b) = (c5262 a b) := tc_col a b (p26880 a b) (p14440 a b) (p19815 a b)
theorem p26882 : (c5262 a b) = (c4167 a b) := tc_sym (p26881 a b)
theorem p26883 : (c4220 a b) = (c4251 a b) := tc_sym (p26873 a b)
theorem p26884 : (c4220 a b) * TCGen.eval a b TCGen.A = (c2168 a b) := tc_cong a b (p26883 a b) (p19685 a b) rfl
theorem p26885 : (c2168 a b) * TCGen.eval a b TCGen.a = (c4220 a b) := tc_inv a b (p26884 a b)
theorem p26886 : (c4220 a b) = (c4251 a b) := tc_sym (p26873 a b)
theorem p26887 : (c4220 a b) * TCGen.eval a b TCGen.B = (c4252 a b) := tc_cong a b (p26886 a b) (p14605 a b) rfl
theorem p26888 : (c4252 a b) * TCGen.eval a b TCGen.b = (c4220 a b) := tc_inv a b (p26887 a b)
theorem p26889 : (c2143 a b) = (c4254 a b) := tc_sym (p26876 a b)
theorem p26890 : (c2143 a b) * TCGen.eval a b TCGen.a = (c4137 a b) := tc_cong a b (p26889 a b) (p25277 a b) rfl
theorem p26891 : (c4137 a b) * TCGen.eval a b TCGen.A = (c2143 a b) := tc_inv a b (p26890 a b)
theorem p26892 : (c2143 a b) = (c4254 a b) := tc_sym (p26876 a b)
theorem p26893 : (c4802 a b) = (c5229 a b) := tc_col a b (p26892 a b) (p16480 a b) (p19417 a b)
theorem p26894 : (c5229 a b) = (c4802 a b) := tc_sym (p26893 a b)
theorem p26895 : (c2143 a b) = (c4254 a b) := tc_sym (p26876 a b)
theorem p26896 : (c2142 a b) = (c5224 a b) := tc_col a b (p26895 a b) (p6738 a b) (p19420 a b)
theorem p26897 : (c5224 a b) = (c2142 a b) := tc_sym (p26896 a b)
theorem p26898 : (c4167 a b) = (c5262 a b) := tc_sym (p26882 a b)
theorem p26899 : (c1914 a b) = (c5263 a b) := tc_col a b (p26898 a b) (p22720 a b) (p19817 a b)
theorem p26900 : (c5263 a b) = (c1914 a b) := tc_sym (p26899 a b)
theorem p26901 : (c4802 a b) = (c5229 a b) := tc_sym (p26894 a b)
theorem p26902 : (c4802 a b) * TCGen.eval a b TCGen.A = (c5228 a b) := tc_cong a b (p26901 a b) (p19364 a b) rfl
theorem p26903 : (c5228 a b) * TCGen.eval a b TCGen.a = (c4802 a b) := tc_inv a b (p26902 a b)
theorem p26904 : (c2142 a b) = (c5224 a b) := tc_sym (p26897 a b)
theorem p26905 : (c2142 a b) * TCGen.eval a b TCGen.a = (c1996 a b) := tc_cong a b (p26904 a b) (p19095 a b) rfl
theorem p26906 : (c1996 a b) * TCGen.eval a b TCGen.A = (c2142 a b) := tc_inv a b (p26905 a b)
theorem p26907 : (c2142 a b) = (c5224 a b) := tc_sym (p26897 a b)
theorem p26908 : (c2141 a b) = (c647 a b) := tc_col a b (p26907 a b) (p6736 a b) (p19656 a b)
theorem p26909 : (c647 a b) = (c2141 a b) := tc_sym (p26908 a b)
theorem p26910 : (c2141 a b) = (c647 a b) := tc_sym (p26909 a b)
theorem p26911 : (c2142 a b) = (c5224 a b) := tc_sym (p26897 a b)
theorem p26912 : (c2142 a b) * TCGen.eval a b TCGen.B = (c5223 a b) := tc_cong a b (p26911 a b) (p18884 a b) rfl
theorem p26913 : (c5223 a b) * TCGen.eval a b TCGen.b = (c2142 a b) := tc_inv a b (p26912 a b)
theorem p26914 : (c1914 a b) = (c5263 a b) := tc_sym (p26900 a b)
theorem p26915 : (c4329 a b) = (c5264 a b) := tc_col a b (p26914 a b) (p22716 a b) (p19819 a b)
theorem p26916 : (c5264 a b) = (c4329 a b) := tc_sym (p26915 a b)
theorem p26917 : (c647 a b) = (c2141 a b) := tc_sym (p26910 a b)
theorem p26918 : (c647 a b) * TCGen.eval a b TCGen.a = (c2142 a b) := tc_cong a b (p26917 a b) (p6735 a b) rfl
theorem p26919 : (c2142 a b) * TCGen.eval a b TCGen.A = (c647 a b) := tc_inv a b (p26918 a b)
theorem p26920 : (c647 a b) = (c2141 a b) := tc_sym (p26910 a b)
theorem p26921 : (c1039 a b) = (c2140 a b) := tc_col a b (p26920 a b) (p18751 a b) (p6734 a b)
theorem p26922 : (c2140 a b) = (c1039 a b) := tc_sym (p26921 a b)
theorem p26923 : (c4329 a b) = (c5264 a b) := tc_sym (p26916 a b)
theorem p26924 : (c4330 a b) = (c3558 a b) := tc_col a b (p26923 a b) (p14823 a b) (p19821 a b)
theorem p26925 : (c3558 a b) = (c4330 a b) := tc_sym (p26924 a b)
theorem p26926 : (c4330 a b) = (c3558 a b) := tc_sym (p26925 a b)
theorem p26927 : (c1039 a b) = (c2140 a b) := tc_sym (p26922 a b)
theorem p26928 : (c1040 a b) = (c2139 a b) := tc_col a b (p26927 a b) (p3091 a b) (p6732 a b)
theorem p26929 : (c2139 a b) = (c1040 a b) := tc_sym (p26928 a b)
theorem p26930 : (c3558 a b) = (c4330 a b) := tc_sym (p26926 a b)
theorem p26931 : (c3558 a b) * TCGen.eval a b TCGen.A = (c4329 a b) := tc_cong a b (p26930 a b) (p14824 a b) rfl
theorem p26932 : (c4329 a b) * TCGen.eval a b TCGen.a = (c3558 a b) := tc_inv a b (p26931 a b)
theorem p26933 : (c3558 a b) = (c4330 a b) := tc_sym (p26926 a b)
theorem p26934 : (c4863 a b) = (c4331 a b) := tc_col a b (p26933 a b) (p21424 a b) (p14825 a b)
theorem p26935 : (c4331 a b) = (c4863 a b) := tc_sym (p26934 a b)
theorem p26936 : (c4863 a b) = (c4331 a b) := tc_sym (p26935 a b)
theorem p26937 : (c3558 a b) = (c4330 a b) := tc_sym (p26926 a b)
theorem p26938 : (c3557 a b) = (c4340 a b) := tc_col a b (p26937 a b) (p11502 a b) (p14847 a b)
theorem p26939 : (c4340 a b) = (c3557 a b) := tc_sym (p26938 a b)
theorem p26940 : (c1040 a b) = (c2139 a b) := tc_sym (p26929 a b)
theorem p26941 : (c3202 a b) = (c2138 a b) := tc_col a b (p26940 a b) (p19863 a b) (p6730 a b)
theorem p26942 : (c2138 a b) = (c3202 a b) := tc_sym (p26941 a b)
theorem p26943 : (c3202 a b) = (c2138 a b) := tc_sym (p26942 a b)
theorem p26944 : (c4331 a b) = (c4863 a b) := tc_sym (p26936 a b)
theorem p26945 : (c4331 a b) * TCGen.eval a b TCGen.a = (c3784 a b) := tc_cong a b (p26944 a b) (p21420 a b) rfl
theorem p26946 : (c3784 a b) * TCGen.eval a b TCGen.A = (c4331 a b) := tc_inv a b (p26945 a b)
theorem p26947 : (c4331 a b) = (c4863 a b) := tc_sym (p26936 a b)
theorem p26948 : (c4331 a b) * TCGen.eval a b TCGen.A = (c6669 a b) := tc_cong a b (p26947 a b) (p26636 a b) rfl
theorem p26949 : (c6669 a b) * TCGen.eval a b TCGen.a = (c4331 a b) := tc_inv a b (p26948 a b)
theorem p26950 : (c4331 a b) = (c4863 a b) := tc_sym (p26936 a b)
theorem p26951 : (c4332 a b) = (c4862 a b) := tc_col a b (p26950 a b) (p14827 a b) (p16672 a b)
theorem p26952 : (c4862 a b) = (c4332 a b) := tc_sym (p26951 a b)
theorem p26953 : (c4331 a b) = (c4863 a b) := tc_sym (p26936 a b)
theorem p26954 : (c4331 a b) * TCGen.eval a b TCGen.B = (c3558 a b) := tc_cong a b (p26953 a b) (p21423 a b) rfl
theorem p26955 : (c3558 a b) * TCGen.eval a b TCGen.b = (c4331 a b) := tc_inv a b (p26954 a b)
theorem p26956 : (c3557 a b) = (c4340 a b) := tc_sym (p26939 a b)
theorem p26957 : (c4862 a b) = (c4341 a b) := tc_col a b (p26956 a b) (p21417 a b) (p14849 a b)
theorem p26958 : (c4332 a b) = (c4862 a b) := tc_sym (p26952 a b)
theorem p26959 : (c4332 a b) = (c4341 a b) := tc_trans (p26958 a b) (p26957 a b)
theorem p26960 : (c4341 a b) = (c4332 a b) := tc_sym (p26959 a b)
theorem p26961 : (c2138 a b) = (c3202 a b) := tc_sym (p26943 a b)
theorem p26962 : (c6363 a b) = (c3203 a b) := tc_col a b (p26961 a b) (p25173 a b) (p10453 a b)
theorem p26963 : (c3203 a b) = (c6363 a b) := tc_sym (p26962 a b)
theorem p26964 : (c6363 a b) = (c3203 a b) := tc_sym (p26963 a b)
theorem p26965 : (c2138 a b) = (c3202 a b) := tc_sym (p26943 a b)
theorem p26966 : (c2137 a b) = (c3305 a b) := tc_col a b (p26965 a b) (p6728 a b) (p19869 a b)
theorem p26967 : (c3305 a b) = (c2137 a b) := tc_sym (p26966 a b)
theorem p26968 : (c2138 a b) = (c3202 a b) := tc_sym (p26943 a b)
theorem p26969 : (c2138 a b) * TCGen.eval a b TCGen.b = (c1040 a b) := tc_cong a b (p26968 a b) (p19862 a b) rfl
theorem p26970 : (c1040 a b) * TCGen.eval a b TCGen.B = (c2138 a b) := tc_inv a b (p26969 a b)
theorem p26971 : (c2138 a b) = (c3202 a b) := tc_sym (p26943 a b)
theorem p26972 : (c2138 a b) * TCGen.eval a b TCGen.B = (c3201 a b) := tc_cong a b (p26971 a b) (p10452 a b) rfl
theorem p26973 : (c3201 a b) * TCGen.eval a b TCGen.b = (c2138 a b) := tc_inv a b (p26972 a b)
theorem p26974 : (c4332 a b) = (c4862 a b) := tc_sym (p26952 a b)
theorem p26975 : (c4333 a b) = (c2887 a b) := tc_col a b (p26974 a b) (p14829 a b) (p16670 a b)
theorem p26976 : (c2887 a b) = (c4333 a b) := tc_sym (p26975 a b)
theorem p26977 : (c4333 a b) = (c2887 a b) := tc_sym (p26976 a b)
theorem p26978 : (c4332 a b) = (c4862 a b) := tc_sym (p26952 a b)
theorem p26979 : (c4332 a b) * TCGen.eval a b TCGen.b = (c3557 a b) := tc_cong a b (p26978 a b) (p21418 a b) rfl
theorem p26980 : (c3557 a b) * TCGen.eval a b TCGen.B = (c4332 a b) := tc_inv a b (p26979 a b)
theorem p26981 : (c4332 a b) = (c4341 a b) := tc_sym (p26960 a b)
theorem p26982 : (c4333 a b) = (c4342 a b) := tc_col a b (p26981 a b) (p14829 a b) (p14851 a b)
theorem p26983 : (c2887 a b) = (c4333 a b) := tc_sym (p26977 a b)
theorem p26984 : (c2887 a b) = (c4342 a b) := tc_trans (p26983 a b) (p26982 a b)
theorem p26985 : (c4342 a b) = (c2887 a b) := tc_sym (p26984 a b)
theorem p26986 : (c3203 a b) = (c6363 a b) := tc_sym (p26964 a b)
theorem p26987 : (c3204 a b) = (c6364 a b) := tc_col a b (p26986 a b) (p10455 a b) (p25175 a b)
theorem p26988 : (c6364 a b) = (c3204 a b) := tc_sym (p26987 a b)
theorem p26989 : (c3203 a b) = (c6363 a b) := tc_sym (p26964 a b)
theorem p26990 : (c3203 a b) * TCGen.eval a b TCGen.A = (c2138 a b) := tc_cong a b (p26989 a b) (p25174 a b) rfl
theorem p26991 : (c2138 a b) * TCGen.eval a b TCGen.a = (c3203 a b) := tc_inv a b (p26990 a b)
theorem p26992 : (c2137 a b) = (c3305 a b) := tc_sym (p26967 a b)
theorem p26993 : (c6136 a b) = (c3304 a b) := tc_col a b (p26992 a b) (p24457 a b) (p10708 a b)
theorem p26994 : (c3304 a b) = (c6136 a b) := tc_sym (p26993 a b)
theorem p26995 : (c6136 a b) = (c3304 a b) := tc_sym (p26994 a b)
theorem p26996 : (c2887 a b) = (c4333 a b) := tc_sym (p26977 a b)
theorem p26997 : (c2887 a b) * TCGen.eval a b TCGen.a = (c4334 a b) := tc_cong a b (p26996 a b) (p14831 a b) rfl
theorem p26998 : (c4334 a b) * TCGen.eval a b TCGen.A = (c2887 a b) := tc_inv a b (p26997 a b)
theorem p26999 : (c2887 a b) = (c4333 a b) := tc_sym (p26977 a b)
theorem p27000 : (c2887 a b) * TCGen.eval a b TCGen.A = (c4332 a b) := tc_cong a b (p26999 a b) (p14830 a b) rfl
theorem p27001 : (c4332 a b) * TCGen.eval a b TCGen.a = (c2887 a b) := tc_inv a b (p27000 a b)
theorem p27002 : (c2887 a b) = (c4342 a b) := tc_sym (p26985 a b)
theorem p27003 : (c4334 a b) = (c4343 a b) := tc_col a b (p27002 a b) (p26997 a b) (p14853 a b)
theorem p27004 : (c4343 a b) = (c4334 a b) := tc_sym (p27003 a b)
theorem p27005 : (c3204 a b) = (c6364 a b) := tc_sym (p26988 a b)
theorem p27006 : (c3210 a b) = (c6365 a b) := tc_col a b (p27005 a b) (p19874 a b) (p25177 a b)
theorem p27007 : (c6365 a b) = (c3210 a b) := tc_sym (p27006 a b)
theorem p27008 : (c3304 a b) = (c6136 a b) := tc_sym (p26995 a b)
theorem p27009 : (c3304 a b) * TCGen.eval a b TCGen.a = (c2137 a b) := tc_cong a b (p27008 a b) (p24456 a b) rfl
theorem p27014 : (c3304 a b) = (c6136 a b) := tc_sym (p26995 a b)
theorem p27015 : (c3306 a b) = (c6197 a b) := tc_col a b (p27014 a b) (p19877 a b) (p24627 a b)
theorem p27016 : (c6197 a b) = (c3306 a b) := tc_sym (p27015 a b)
theorem p27017 : (c3304 a b) = (c6136 a b) := tc_sym (p26995 a b)
theorem p27018 : (c3303 a b) = (c6077 a b) := tc_col a b (p27017 a b) (p10706 a b) (p24453 a b)
theorem p27019 : (c6077 a b) = (c3303 a b) := tc_sym (p27018 a b)
theorem p27020 : (c4334 a b) = (c4343 a b) := tc_sym (p27004 a b)
theorem p27021 : (c4334 a b) * TCGen.eval a b TCGen.B = (c4344 a b) := tc_cong a b (p27020 a b) (p14855 a b) rfl
theorem p27022 : (c4344 a b) * TCGen.eval a b TCGen.b = (c4334 a b) := tc_inv a b (p27021 a b)
theorem p27023 : (c3210 a b) = (c6365 a b) := tc_sym (p27007 a b)
theorem p27024 : (c3210 a b) * TCGen.eval a b TCGen.a = (c6177 a b) := tc_cong a b (p27023 a b) (p25179 a b) rfl
theorem p27025 : (c6177 a b) * TCGen.eval a b TCGen.A = (c3210 a b) := tc_inv a b (p27024 a b)
theorem p27026 : (c3306 a b) = (c6197 a b) := tc_sym (p27016 a b)
theorem p27027 : (c3306 a b) * TCGen.eval a b TCGen.A = (c6233 a b) := tc_cong a b (p27026 a b) (p24721 a b) rfl
theorem p27028 : (c6233 a b) * TCGen.eval a b TCGen.a = (c3306 a b) := tc_inv a b (p27027 a b)
theorem p27029 : (c3306 a b) = (c6197 a b) := tc_sym (p27016 a b)
theorem p27030 : (c3302 a b) = (c6178 a b) := tc_col a b (p27029 a b) (p10712 a b) (p24625 a b)
theorem p27031 : (c6178 a b) = (c3302 a b) := tc_sym (p27030 a b)
theorem p27032 : (c3303 a b) = (c6077 a b) := tc_sym (p27019 a b)
theorem p27033 : (c3303 a b) * TCGen.eval a b TCGen.a = (c6081 a b) := tc_cong a b (p27032 a b) (p24307 a b) rfl
theorem p27034 : (c6081 a b) * TCGen.eval a b TCGen.A = (c3303 a b) := tc_inv a b (p27033 a b)
theorem p27035 : (c3303 a b) = (c6077 a b) := tc_sym (p27019 a b)
theorem p27036 : (c3303 a b) * TCGen.eval a b TCGen.A = (c2099 a b) := tc_cong a b (p27035 a b) (p24295 a b) rfl
theorem p27038 : (c3302 a b) = (c6178 a b) := tc_sym (p27031 a b)
theorem p27039 : (c3302 a b) * TCGen.eval a b TCGen.a = (c6179 a b) := tc_cong a b (p27038 a b) (p24580 a b) rfl
theorem p27041 : (c4411 a b) * TCGen.eval a b TCGen.a = (c6716 a b) := rfl
theorem p27043 : (c6716 a b) * TCGen.eval a b TCGen.a = (c6717 a b) := rfl
theorem p27044 : (c6717 a b) * TCGen.eval a b TCGen.A = (c6716 a b) := tc_inv a b (p27043 a b)
theorem p27045 : (c6717 a b) * TCGen.eval a b TCGen.B = (c6718 a b) := rfl
theorem p27046 : (c6718 a b) * TCGen.eval a b TCGen.b = (c6717 a b) := tc_inv a b (p27045 a b)
theorem p27047 : (c6718 a b) * TCGen.eval a b TCGen.B = (c6530 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6850 a b)) (p6858 a b)) (p8025 a b)) (p8021 a b)) (p12863 a b)) (p12865 a b)) (p19702 a b)) (p27041 a b)) (p27043 a b)) (p27045 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p26415 a b)) (p13052 a b)) (p26386 a b)) (p26208 a b)) rfl
theorem p27048 : (c6530 a b) * TCGen.eval a b TCGen.b = (c6718 a b) := tc_inv a b (p27047 a b)
theorem p27049 : (c6144 a b) * TCGen.eval a b TCGen.a = (c6719 a b) := rfl
theorem p27050 : (c6719 a b) * TCGen.eval a b TCGen.A = (c6144 a b) := tc_inv a b (p27049 a b)
theorem p27051 : (c6719 a b) * TCGen.eval a b TCGen.b = (c6720 a b) := rfl
theorem p27052 : (c6720 a b) * TCGen.eval a b TCGen.B = (c6719 a b) := tc_inv a b (p27051 a b)
theorem p27053 : (c6720 a b) * TCGen.eval a b TCGen.a = (c6721 a b) := rfl
theorem p27054 : (c6721 a b) * TCGen.eval a b TCGen.A = (c6720 a b) := tc_inv a b (p27053 a b)
theorem p27055 : (c6721 a b) * TCGen.eval a b TCGen.B = (c6722 a b) := rfl
theorem p27056 : (c6722 a b) * TCGen.eval a b TCGen.b = (c6721 a b) := tc_inv a b (p27055 a b)
theorem p27057 : (c6722 a b) * TCGen.eval a b TCGen.a = (c3965 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6195 a b)) (p6348 a b)) (p6834 a b)) (p6836 a b)) (p24029 a b)) (p24021 a b)) (p24482 a b)) (p27049 a b)) (p27051 a b)) (p27053 a b)) (p27055 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p26415 a b)) (p13051 a b)) (p13082 a b)) rfl
theorem p27058 : (c3965 a b) * TCGen.eval a b TCGen.A = (c6722 a b) := tc_inv a b (p27057 a b)
theorem p27059 : (c5228 a b) * TCGen.eval a b TCGen.b = (c6723 a b) := rfl
theorem p27061 : (c6723 a b) * TCGen.eval a b TCGen.a = (c6724 a b) := rfl
theorem p27062 : (c6724 a b) * TCGen.eval a b TCGen.A = (c6723 a b) := tc_inv a b (p27061 a b)
theorem p27063 : (c6724 a b) * TCGen.eval a b TCGen.b = (c6725 a b) := rfl
theorem p27064 : (c6725 a b) * TCGen.eval a b TCGen.B = (c6724 a b) := tc_inv a b (p27063 a b)
theorem p27065 : (c6725 a b) * TCGen.eval a b TCGen.A = (c6664 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6195 a b)) (p6744 a b)) (p6742 a b)) (p6740 a b)) (p16480 a b)) (p26902 a b)) (p27059 a b)) (p27061 a b)) (p27063 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p537 a b)) (p26375 a b)) (p26171 a b)) (p26169 a b)) (p26624 a b)) rfl
theorem p27066 : (c6664 a b) * TCGen.eval a b TCGen.a = (c6725 a b) := tc_inv a b (p27065 a b)
theorem p27067 : (c4776 a b) * TCGen.eval a b TCGen.a = (c6726 a b) := rfl
theorem p27069 : (c6726 a b) * TCGen.eval a b TCGen.b = (c6727 a b) := rfl
theorem p27071 : (c6727 a b) * TCGen.eval a b TCGen.A = (c6728 a b) := rfl
theorem p27073 : (c6728 a b) * TCGen.eval a b TCGen.B = (c6729 a b) := rfl
theorem p27075 : (c6729 a b) * TCGen.eval a b TCGen.a = (c6599 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6195 a b)) (p6744 a b)) (p6906 a b)) (p7148 a b)) (p16406 a b)) (p16415 a b)) (p16413 a b)) (p27067 a b)) (p27069 a b)) (p27071 a b)) (p27073 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p26415 a b)) (p26781 a b)) (p26786 a b)) rfl
theorem p27077 : (c3969 a b) * TCGen.eval a b TCGen.b = (c3951 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p538 a b)) (p6195 a b)) (p6799 a b)) (p6812 a b)) (p542 a b)) (p290 a b)) (p227 a b)) (p4933 a b)) (p4939 a b)) (p6952 a b)) (p13093 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c207 a b)) (p537 a b)) (p25954 a b)) (p13053 a b)) (p13051 a b)) rfl
theorem p27078 : (c3969 a b) = (c3965 a b) := tc_col_i a b (p27077 a b) (p13082 a b) rfl
theorem p27079 : (c3965 a b) = (c3969 a b) := tc_sym (p27078 a b)
theorem p27080 : (c3969 a b) = (c3965 a b) := tc_sym (p27079 a b)
theorem p27081 : (c3965 a b) = (c3969 a b) := tc_sym (p27080 a b)
theorem p27082 : (c4042 a b) = (c4040 a b) := tc_col a b (p27081 a b) (p13381 a b) (p13375 a b)
theorem p27083 : (c4040 a b) = (c4042 a b) := tc_sym (p27082 a b)
theorem p27084 : (c4042 a b) = (c4040 a b) := tc_sym (p27083 a b)
theorem p27085 : (c3965 a b) = (c3969 a b) := tc_sym (p27080 a b)
theorem p27086 : (c3966 a b) = (c2204 a b) := tc_col a b (p27085 a b) (p13084 a b) (p13094 a b)
theorem p27087 : (c2204 a b) = (c3966 a b) := tc_sym (p27086 a b)
theorem p27088 : (c3966 a b) = (c2204 a b) := tc_sym (p27087 a b)
theorem p27089 : (c4040 a b) = (c4042 a b) := tc_sym (p27084 a b)
theorem p27090 : (c4040 a b) * TCGen.eval a b TCGen.A = (c3965 a b) := tc_cong a b (p27089 a b) (p13382 a b) rfl
theorem p27091 : (c3965 a b) * TCGen.eval a b TCGen.a = (c4040 a b) := tc_inv a b (p27090 a b)
theorem p27092 : (c4040 a b) = (c4042 a b) := tc_sym (p27084 a b)
theorem p27093 : (c5646 a b) = (c4043 a b) := tc_col a b (p27092 a b) (p22027 a b) (p13383 a b)
theorem p27094 : (c4043 a b) = (c5646 a b) := tc_sym (p27093 a b)
theorem p27095 : (c5646 a b) = (c4043 a b) := tc_sym (p27094 a b)
theorem p27096 : (c2204 a b) = (c3966 a b) := tc_sym (p27088 a b)
theorem p27097 : (c1644 a b) = (c3967 a b) := tc_col a b (p27096 a b) (p12947 a b) (p13086 a b)
theorem p27098 : (c3967 a b) = (c1644 a b) := tc_sym (p27097 a b)
theorem p27099 : (c2204 a b) = (c3966 a b) := tc_sym (p27088 a b)
theorem p27100 : (c3990 a b) = (c6652 a b) := tc_col a b (p27099 a b) (p13170 a b) (p26594 a b)
theorem p27101 : (c6652 a b) = (c3990 a b) := tc_sym (p27100 a b)
theorem p27102 : (c2204 a b) = (c3966 a b) := tc_sym (p27088 a b)
theorem p27103 : (c2204 a b) * TCGen.eval a b TCGen.b = (c3965 a b) := tc_cong a b (p27102 a b) (p13085 a b) rfl
theorem p27104 : (c3965 a b) * TCGen.eval a b TCGen.B = (c2204 a b) := tc_inv a b (p27103 a b)
theorem p27105 : (c4043 a b) = (c5646 a b) := tc_sym (p27095 a b)
theorem p27106 : (c5609 a b) = (c5645 a b) := tc_col a b (p27105 a b) (p21923 a b) (p22025 a b)
theorem p27107 : (c5645 a b) = (c5609 a b) := tc_sym (p27106 a b)
theorem p27108 : (c4043 a b) = (c5646 a b) := tc_sym (p27095 a b)
theorem p27109 : (c4043 a b) * TCGen.eval a b TCGen.b = (c4040 a b) := tc_cong a b (p27108 a b) (p22026 a b) rfl
theorem p27110 : (c4040 a b) * TCGen.eval a b TCGen.B = (c4043 a b) := tc_inv a b (p27109 a b)
theorem p27111 : (c1644 a b) = (c3967 a b) := tc_sym (p27098 a b)
theorem p27112 : (c1643 a b) = (c1647 a b) := tc_col a b (p27111 a b) (p5109 a b) (p13088 a b)
theorem p27113 : (c1647 a b) = (c1643 a b) := tc_sym (p27112 a b)
theorem p27114 : (c3990 a b) = (c6652 a b) := tc_sym (p27101 a b)
theorem p27115 : (c3990 a b) * TCGen.eval a b TCGen.B = (c6651 a b) := tc_cong a b (p27114 a b) (p26592 a b) rfl
theorem p27116 : (c6651 a b) * TCGen.eval a b TCGen.b = (c3990 a b) := tc_inv a b (p27115 a b)
theorem p27117 : (c5609 a b) = (c5645 a b) := tc_sym (p27107 a b)
theorem p27118 : (c5647 a b) = (c5644 a b) := tc_col a b (p27117 a b) (p22028 a b) (p22023 a b)
theorem p27119 : (c5644 a b) = (c5647 a b) := tc_sym (p27118 a b)
theorem p27120 : (c5647 a b) = (c5644 a b) := tc_sym (p27119 a b)
theorem p27121 : (c1643 a b) = (c1647 a b) := tc_sym (p27113 a b)
theorem p27122 : (c1642 a b) = (c1646 a b) := tc_col a b (p27121 a b) (p5107 a b) (p5117 a b)
theorem p27123 : (c1646 a b) = (c1642 a b) := tc_sym (p27122 a b)
theorem p27124 : (c1643 a b) = (c1647 a b) := tc_sym (p27113 a b)
theorem p27125 : (c1643 a b) * TCGen.eval a b TCGen.B = (c1648 a b) := tc_cong a b (p27124 a b) (p5118 a b) rfl
theorem p27126 : (c1648 a b) * TCGen.eval a b TCGen.b = (c1643 a b) := tc_inv a b (p27125 a b)
theorem p27127 : (c5644 a b) = (c5647 a b) := tc_sym (p27120 a b)
theorem p27128 : (c5644 a b) * TCGen.eval a b TCGen.b = (c5609 a b) := tc_cong a b (p27127 a b) (p22029 a b) rfl
theorem p27129 : (c5609 a b) * TCGen.eval a b TCGen.B = (c5644 a b) := tc_inv a b (p27128 a b)
theorem p27130 : (c1642 a b) = (c1646 a b) := tc_sym (p27123 a b)
theorem p27131 : (c1642 a b) * TCGen.eval a b TCGen.b = (c1645 a b) := tc_cong a b (p27130 a b) (p5115 a b) rfl
theorem p27132 : (c1645 a b) * TCGen.eval a b TCGen.B = (c1642 a b) := tc_inv a b (p27131 a b)
theorem p27133 : (c6708 a b) * TCGen.eval a b TCGen.B = (c6730 a b) := rfl
theorem p27134 : (c6730 a b) * TCGen.eval a b TCGen.b = (c6708 a b) := tc_inv a b (p27133 a b)
theorem p27135 : (c6730 a b) * TCGen.eval a b TCGen.a = (c6731 a b) := rfl
theorem p27136 : (c6731 a b) * TCGen.eval a b TCGen.A = (c6730 a b) := tc_inv a b (p27135 a b)
theorem p27137 : (c6731 a b) * TCGen.eval a b TCGen.a = (c6732 a b) := rfl
theorem p27138 : (c6732 a b) * TCGen.eval a b TCGen.A = (c6731 a b) := tc_inv a b (p27137 a b)
theorem p27139 : (c6732 a b) * TCGen.eval a b TCGen.B = (c2184 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p17164 a b)) (p26758 a b)) (p26542 a b)) (p26843 a b)) (p27133 a b)) (p27135 a b)) (p27137 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6195 a b)) (p6744 a b)) (p6903 a b)) rfl
theorem p27140 : (c2184 a b) * TCGen.eval a b TCGen.b = (c6732 a b) := tc_inv a b (p27139 a b)
theorem p27141 : (c5628 a b) * TCGen.eval a b TCGen.b = (c4168 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p17164 a b)) (p17228 a b)) (p26774 a b)) (p26775 a b)) (p17230 a b)) (p21969 a b)) (p26807 a b)) (p26808 a b)) (p21967 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p6858 a b)) (p19687 a b)) (p14267 a b)) (p14266 a b)) rfl
theorem p27142 : (c5628 a b) = (c3269 a b) := tc_col_i a b (p27141 a b) (p19946 a b) rfl
theorem p27143 : (c3269 a b) = (c5628 a b) := tc_sym (p27142 a b)
theorem p27144 : (c5628 a b) = (c3269 a b) := tc_sym (p27143 a b)
theorem p27145 : (c3269 a b) = (c5628 a b) := tc_sym (p27144 a b)
theorem p27146 : (c4338 a b) = (c5629 a b) := tc_col a b (p27145 a b) (p19942 a b) (p21966 a b)
theorem p27147 : (c5629 a b) = (c4338 a b) := tc_sym (p27146 a b)
theorem p27148 : (c3269 a b) = (c5628 a b) := tc_sym (p27144 a b)
theorem p27149 : (c724 a b) = (c5627 a b) := tc_col a b (p27148 a b) (p10620 a b) (p21965 a b)
theorem p27150 : (c5627 a b) = (c724 a b) := tc_sym (p27149 a b)
theorem p27151 : (c4338 a b) = (c5629 a b) := tc_sym (p27147 a b)
theorem p27152 : (c4338 a b) * TCGen.eval a b TCGen.A = (c6631 a b) := tc_cong a b (p27151 a b) (p26807 a b) rfl
theorem p27153 : (c6631 a b) * TCGen.eval a b TCGen.a = (c4338 a b) := tc_inv a b (p27152 a b)
theorem p27154 : (c4338 a b) = (c5629 a b) := tc_sym (p27147 a b)
theorem p27155 : (c6312 a b) = (c5060 a b) := tc_col a b (p27154 a b) (p25022 a b) (p21968 a b)
theorem p27156 : (c5060 a b) = (c6312 a b) := tc_sym (p27155 a b)
theorem p27157 : (c6312 a b) = (c5060 a b) := tc_sym (p27156 a b)
theorem p27158 : (c724 a b) = (c5627 a b) := tc_sym (p27150 a b)
theorem p27159 : (c415 a b) = (c5626 a b) := tc_col a b (p27158 a b) (p2145 a b) (p21963 a b)
theorem p27160 : (c5626 a b) = (c415 a b) := tc_sym (p27159 a b)
theorem p27161 : (c5060 a b) = (c6312 a b) := tc_sym (p27157 a b)
theorem p27162 : (c5059 a b) = (c6311 a b) := tc_col a b (p27161 a b) (p17231 a b) (p25020 a b)
theorem p27163 : (c6311 a b) = (c5059 a b) := tc_sym (p27162 a b)
theorem p27164 : (c5060 a b) = (c6312 a b) := tc_sym (p27157 a b)
theorem p27165 : (c5060 a b) * TCGen.eval a b TCGen.b = (c4338 a b) := tc_cong a b (p27164 a b) (p25021 a b) rfl
theorem p27166 : (c4338 a b) * TCGen.eval a b TCGen.B = (c5060 a b) := tc_inv a b (p27165 a b)
theorem p27167 : (c415 a b) = (c5626 a b) := tc_sym (p27160 a b)
theorem p27168 : (c412 a b) = (c5625 a b) := tc_col a b (p27167 a b) (p1141 a b) (p21961 a b)
theorem p27169 : (c5625 a b) = (c412 a b) := tc_sym (p27168 a b)
theorem p27170 : (c5059 a b) = (c6311 a b) := tc_sym (p27163 a b)
theorem p27171 : (c6707 a b) = (c6310 a b) := tc_col a b (p27170 a b) (p26777 a b) (p25018 a b)
theorem p27172 : (c6310 a b) = (c6707 a b) := tc_sym (p27171 a b)
theorem p27173 : (c6707 a b) = (c6310 a b) := tc_sym (p27172 a b)
theorem p27174 : (c412 a b) = (c5625 a b) := tc_sym (p27169 a b)
theorem p27175 : (c1167 a b) = (c5624 a b) := tc_col a b (p27174 a b) (p3439 a b) (p21959 a b)
theorem p27176 : (c5624 a b) = (c1167 a b) := tc_sym (p27175 a b)
theorem p27177 : (c6310 a b) = (c6707 a b) := tc_sym (p27173 a b)
theorem p27178 : (c6310 a b) * TCGen.eval a b TCGen.B = (c5059 a b) := tc_cong a b (p27177 a b) (p26778 a b) rfl
theorem p27179 : (c5059 a b) * TCGen.eval a b TCGen.b = (c6310 a b) := tc_inv a b (p27178 a b)
theorem p27180 : (c1167 a b) = (c5624 a b) := tc_sym (p27176 a b)
theorem p27181 : (c1174 a b) = (c5623 a b) := tc_col a b (p27180 a b) (p3456 a b) (p21957 a b)
theorem p27182 : (c5623 a b) = (c1174 a b) := tc_sym (p27181 a b)
theorem p27183 : (c1174 a b) = (c5623 a b) := tc_sym (p27182 a b)
theorem p27184 : (c5285 a b) = (c4041 a b) := tc_col a b (p27183 a b) (p20026 a b) (p21955 a b)
theorem p27185 : (c4041 a b) = (c5285 a b) := tc_sym (p27184 a b)
theorem p27186 : (c5285 a b) = (c4041 a b) := tc_sym (p27185 a b)
theorem p27187 : (c4041 a b) = (c5285 a b) := tc_sym (p27186 a b)
theorem p27188 : (c4041 a b) * TCGen.eval a b TCGen.a = (c1174 a b) := tc_cong a b (p27187 a b) (p20025 a b) rfl
theorem p27189 : (c1174 a b) * TCGen.eval a b TCGen.A = (c4041 a b) := tc_inv a b (p27188 a b)
theorem p27190 : (c4041 a b) = (c5285 a b) := tc_sym (p27186 a b)
theorem p27191 : (c5641 a b) = (c5284 a b) := tc_col a b (p27190 a b) (p22011 a b) (p20024 a b)
theorem p27192 : (c5284 a b) = (c5641 a b) := tc_sym (p27191 a b)
theorem p27193 : (c5641 a b) = (c5284 a b) := tc_sym (p27192 a b)
theorem p27194 : (c5284 a b) = (c5641 a b) := tc_sym (p27193 a b)
theorem p27195 : (c5284 a b) * TCGen.eval a b TCGen.a = (c4041 a b) := tc_cong a b (p27194 a b) (p22010 a b) rfl
theorem p27196 : (c4041 a b) * TCGen.eval a b TCGen.A = (c5284 a b) := tc_inv a b (p27195 a b)
theorem p27197 : (c5284 a b) = (c5641 a b) := tc_sym (p27193 a b)
theorem p27198 : (c5284 a b) * TCGen.eval a b TCGen.b = (c5640 a b) := tc_cong a b (p27197 a b) (p22009 a b) rfl
theorem p27199 : (c5640 a b) * TCGen.eval a b TCGen.B = (c5284 a b) := tc_inv a b (p27198 a b)
theorem p27200 : (c6310 a b) * TCGen.eval a b TCGen.a = (c6733 a b) := rfl
theorem p27201 : (c6733 a b) * TCGen.eval a b TCGen.A = (c6310 a b) := tc_inv a b (p27200 a b)
theorem p27202 : (c6733 a b) * TCGen.eval a b TCGen.a = (c6734 a b) := rfl
theorem p27203 : (c6734 a b) * TCGen.eval a b TCGen.A = (c6733 a b) := tc_inv a b (p27202 a b)
theorem p27204 : (c6734 a b) * TCGen.eval a b TCGen.b = (c6735 a b) := rfl
theorem p27205 : (c6735 a b) * TCGen.eval a b TCGen.B = (c6734 a b) := tc_inv a b (p27204 a b)
theorem p27206 : (c6735 a b) * TCGen.eval a b TCGen.b = (c6736 a b) := rfl
theorem p27208 : (c6736 a b) * TCGen.eval a b TCGen.a = (c2401 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p17164 a b)) (p17228 a b)) (p27179 a b)) (p27200 a b)) (p27202 a b)) (p27204 a b)) (p27206 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p540 a b)) (p6811 a b)) (p6791 a b)) (p6253 a b)) (p6370 a b)) (p6756 a b)) (p7884 a b)) rfl
theorem p27209 : (c2401 a b) * TCGen.eval a b TCGen.A = (c6736 a b) := tc_inv a b (p27208 a b)
theorem p27210 : (c6638 a b) * TCGen.eval a b TCGen.B = (c6737 a b) := rfl
theorem p27211 : (c6737 a b) * TCGen.eval a b TCGen.b = (c6638 a b) := tc_inv a b (p27210 a b)
theorem p27212 : (c6737 a b) * TCGen.eval a b TCGen.A = (c6738 a b) := rfl
theorem p27213 : (c6738 a b) * TCGen.eval a b TCGen.a = (c6737 a b) := tc_inv a b (p27212 a b)
theorem p27214 : (c6737 a b) * TCGen.eval a b TCGen.a = (c6739 a b) := rfl
theorem p27215 : (c6739 a b) * TCGen.eval a b TCGen.A = (c6737 a b) := tc_inv a b (p27214 a b)
theorem p27216 : (c6739 a b) * TCGen.eval a b TCGen.B = (c5075 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p17164 a b)) (p26758 a b)) (p26684 a b)) (p26683 a b)) (p26542 a b)) (p27210 a b)) (p27212 a b)) (p27213 a b)) (p27214 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p6852 a b)) (p17316 a b)) (p26804 a b)) (p26805 a b)) rfl
theorem p27217 : (c5075 a b) * TCGen.eval a b TCGen.b = (c6739 a b) := tc_inv a b (p27216 a b)
theorem p27218 : (c6698 a b) * TCGen.eval a b TCGen.a = (c6740 a b) := rfl
theorem p27220 : (c6740 a b) * TCGen.eval a b TCGen.a = (c6741 a b) := rfl
theorem p27222 : (c6741 a b) * TCGen.eval a b TCGen.B = (c6742 a b) := rfl
theorem p27224 : (c6742 a b) * TCGen.eval a b TCGen.B = (c6736 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p17164 a b)) (p26758 a b)) (p26714 a b)) (p27218 a b)) (p27220 a b)) (p27222 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6195 a b)) (p6799 a b)) (p6791 a b)) (p6253 a b)) (p6347 a b)) (p7487 a b)) (p7884 a b)) (p27209 a b)) rfl
theorem p27225 : (c6736 a b) * TCGen.eval a b TCGen.b = (c6742 a b) := tc_inv a b (p27224 a b)
theorem p27226 : (c860 a b) * TCGen.eval a b TCGen.a = (c6743 a b) := rfl
theorem p27227 : (c6743 a b) * TCGen.eval a b TCGen.A = (c860 a b) := tc_inv a b (p27226 a b)
theorem p27228 : (c6743 a b) * TCGen.eval a b TCGen.b = (c6744 a b) := rfl
theorem p27229 : (c6744 a b) * TCGen.eval a b TCGen.B = (c6743 a b) := tc_inv a b (p27228 a b)
theorem p27230 : (c6744 a b) * TCGen.eval a b TCGen.a = (c6745 a b) := rfl
theorem p27231 : (c6745 a b) * TCGen.eval a b TCGen.A = (c6744 a b) := tc_inv a b (p27230 a b)
theorem p27232 : (c6745 a b) * TCGen.eval a b TCGen.B = (c6746 a b) := rfl
theorem p27233 : (c6746 a b) * TCGen.eval a b TCGen.b = (c6745 a b) := tc_inv a b (p27232 a b)
theorem p27234 : (c6746 a b) * TCGen.eval a b TCGen.a = (c6747 a b) := rfl
theorem p27235 : (c6747 a b) * TCGen.eval a b TCGen.A = (c6746 a b) := tc_inv a b (p27234 a b)
theorem p27236 : (c6747 a b) * TCGen.eval a b TCGen.b = (c6748 a b) := rfl
theorem p27237 : (c6748 a b) * TCGen.eval a b TCGen.B = (c6747 a b) := tc_inv a b (p27236 a b)
theorem p27238 : (c6748 a b) * TCGen.eval a b TCGen.a = (c1842 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p6852 a b)) (p17318 a b)) (p2516 a b)) (p27226 a b)) (p27228 a b)) (p27230 a b)) (p27232 a b)) (p27234 a b)) (p27236 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6195 a b)) (p6744 a b)) (p6906 a b)) (p17733 a b)) (p5731 a b)) rfl
theorem p27239 : (c1842 a b) * TCGen.eval a b TCGen.A = (c6748 a b) := tc_inv a b (p27238 a b)
theorem p27240 : (c6739 a b) * TCGen.eval a b TCGen.a = (c6749 a b) := rfl
theorem p27241 : (c6749 a b) * TCGen.eval a b TCGen.A = (c6739 a b) := tc_inv a b (p27240 a b)
theorem p27242 : (c6749 a b) * TCGen.eval a b TCGen.b = (c6750 a b) := rfl
theorem p27243 : (c6750 a b) * TCGen.eval a b TCGen.B = (c6749 a b) := tc_inv a b (p27242 a b)
theorem p27244 : (c6750 a b) * TCGen.eval a b TCGen.A = (c6751 a b) := rfl
theorem p27245 : (c6751 a b) * TCGen.eval a b TCGen.a = (c6750 a b) := tc_inv a b (p27244 a b)
theorem p27246 : (c6751 a b) * TCGen.eval a b TCGen.b = (c6752 a b) := rfl
theorem p27247 : (c6752 a b) * TCGen.eval a b TCGen.B = (c6751 a b) := tc_inv a b (p27246 a b)
theorem p27248 : (c6752 a b) * TCGen.eval a b TCGen.a = (c5341 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p6852 a b)) (p17316 a b)) (p27217 a b)) (p27240 a b)) (p27242 a b)) (p27244 a b)) (p27246 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p540 a b)) (p542 a b)) (p593 a b)) (p2722 a b)) (p2720 a b)) (p18661 a b)) (p20478 a b)) rfl
theorem p27249 : (c5341 a b) * TCGen.eval a b TCGen.A = (c6752 a b) := tc_inv a b (p27248 a b)
theorem p27250 : (c5075 a b) * TCGen.eval a b TCGen.B = (c6753 a b) := rfl
theorem p27251 : (c6753 a b) * TCGen.eval a b TCGen.b = (c5075 a b) := tc_inv a b (p27250 a b)
theorem p27252 : (c6753 a b) * TCGen.eval a b TCGen.a = (c6754 a b) := rfl
theorem p27253 : (c6754 a b) * TCGen.eval a b TCGen.A = (c6753 a b) := tc_inv a b (p27252 a b)
theorem p27254 : (c6754 a b) * TCGen.eval a b TCGen.b = (c6755 a b) := rfl
theorem p27255 : (c6755 a b) * TCGen.eval a b TCGen.B = (c6754 a b) := tc_inv a b (p27254 a b)
theorem p27256 : (c6755 a b) * TCGen.eval a b TCGen.A = (c6756 a b) := rfl
theorem p27257 : (c6756 a b) * TCGen.eval a b TCGen.a = (c6755 a b) := tc_inv a b (p27256 a b)
theorem p27258 : (c6756 a b) * TCGen.eval a b TCGen.B = (c6757 a b) := rfl
theorem p27259 : (c6757 a b) * TCGen.eval a b TCGen.b = (c6756 a b) := tc_inv a b (p27258 a b)
theorem p27260 : (c6757 a b) * TCGen.eval a b TCGen.a = (c6758 a b) := rfl
theorem p27261 : (c6758 a b) * TCGen.eval a b TCGen.A = (c6757 a b) := tc_inv a b (p27260 a b)
theorem p27262 : (c6758 a b) * TCGen.eval a b TCGen.b = (c6759 a b) := rfl
theorem p27263 : (c6759 a b) * TCGen.eval a b TCGen.B = (c6758 a b) := tc_inv a b (p27262 a b)
theorem p27264 : (c6759 a b) * TCGen.eval a b TCGen.A = (c2442 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p6852 a b)) (p17316 a b)) (p27250 a b)) (p27252 a b)) (p27254 a b)) (p27256 a b)) (p27258 a b)) (p27260 a b)) (p27262 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6195 a b)) (p6348 a b)) (p6834 a b)) (p7993 a b)) (p7991 a b)) rfl
theorem p27265 : (c2442 a b) * TCGen.eval a b TCGen.a = (c6759 a b) := tc_inv a b (p27264 a b)
theorem p27266 : (c4219 a b) * TCGen.eval a b TCGen.b = (c6760 a b) := rfl
theorem p27267 : (c6760 a b) * TCGen.eval a b TCGen.B = (c4219 a b) := tc_inv a b (p27266 a b)
theorem p27268 : (c6760 a b) * TCGen.eval a b TCGen.b = (c4252 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p6850 a b)) (p6852 a b)) (p6854 a b)) (p8024 a b)) (p26885 a b)) (p14439 a b)) (p27266 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c208 a b)) (p540 a b)) (p6811 a b)) (p6798 a b)) (p6744 a b)) (p6906 a b)) (p13226 a b)) (p13227 a b)) (p26878 a b)) rfl
theorem p27269 : (c4252 a b) * TCGen.eval a b TCGen.B = (c6760 a b) := tc_inv a b (p27268 a b)
theorem p27270 : (c5033 a b) * TCGen.eval a b TCGen.a = (c6761 a b) := rfl
theorem p27271 : (c6761 a b) * TCGen.eval a b TCGen.A = (c5033 a b) := tc_inv a b (p27270 a b)
theorem p27272 : (c6761 a b) * TCGen.eval a b TCGen.b = (c6762 a b) := rfl
theorem p27273 : (c6762 a b) * TCGen.eval a b TCGen.B = (c6761 a b) := tc_inv a b (p27272 a b)
theorem p27274 : (c6762 a b) * TCGen.eval a b TCGen.a = (c2226 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c209 a b)) (p542 a b)) (p291 a b)) (p1824 a b)) (p6933 a b)) (p6968 a b)) (p17153 a b)) (p27270 a b)) (p27272 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c209 a b)) (p6811 a b)) (p6791 a b)) (p6253 a b)) (p1833 a b)) (p17643 a b)) (p17599 a b)) (p7062 a b)) rfl
theorem p27275 : (c2226 a b) * TCGen.eval a b TCGen.A = (c6762 a b) := tc_inv a b (p27274 a b)
theorem p27276 : (c6018 a b) * TCGen.eval a b TCGen.b = (c6763 a b) := rfl
theorem p27277 : (c6763 a b) * TCGen.eval a b TCGen.B = (c6018 a b) := tc_inv a b (p27276 a b)
theorem p27278 : (c6763 a b) * TCGen.eval a b TCGen.b = (c2184 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c209 a b)) (p542 a b)) (p291 a b)) (p293 a b)) (p17817 a b)) (p17789 a b)) (p18549 a b)) (p10353 a b)) (p9286 a b)) (p23866 a b)) (p24113 a b)) (p27276 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c209 a b)) (p6811 a b)) (p6798 a b)) (p6744 a b)) (p6903 a b)) rfl
theorem p27279 : (c2184 a b) * TCGen.eval a b TCGen.B = (c6763 a b) := tc_inv a b (p27278 a b)
theorem p27280 : (c6015 a b) * TCGen.eval a b TCGen.a = (c6764 a b) := rfl
theorem p27281 : (c6764 a b) * TCGen.eval a b TCGen.A = (c6015 a b) := tc_inv a b (p27280 a b)
theorem p27282 : (c6764 a b) * TCGen.eval a b TCGen.B = (c6732 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c209 a b)) (p542 a b)) (p291 a b)) (p2069 a b)) (p17793 a b)) (p17789 a b)) (p18549 a b)) (p18066 a b)) (p17826 a b)) (p24105 a b)) (p27280 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c209 a b)) (p541 a b)) (p6195 a b)) (p6744 a b)) (p6903 a b)) (p27140 a b)) rfl
theorem p27283 : (c6732 a b) * TCGen.eval a b TCGen.b = (c6764 a b) := tc_inv a b (p27282 a b)
theorem p27284 : (c3123 a b) * TCGen.eval a b TCGen.a = (c6765 a b) := rfl
theorem p27286 : (c6765 a b) * TCGen.eval a b TCGen.a = (c6239 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p489 a b)) (p4022 a b)) (p4133 a b)) (p10173 a b)) (p10189 a b)) (p27284 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p546 a b)) (p548 a b)) (p11884 a b)) (p24747 a b)) rfl
theorem p27287 : (c6239 a b) * TCGen.eval a b TCGen.A = (c6765 a b) := tc_inv a b (p27286 a b)
theorem p27288 : (c4658 a b) * TCGen.eval a b TCGen.b = (c6766 a b) := rfl
theorem p27289 : (c6766 a b) * TCGen.eval a b TCGen.B = (c4658 a b) := tc_inv a b (p27288 a b)
theorem p27290 : (c6766 a b) * TCGen.eval a b TCGen.a = (c6767 a b) := rfl
theorem p27291 : (c6767 a b) * TCGen.eval a b TCGen.A = (c6766 a b) := tc_inv a b (p27290 a b)
theorem p27292 : (c6767 a b) * TCGen.eval a b TCGen.b = (c6768 a b) := rfl
theorem p27293 : (c6768 a b) * TCGen.eval a b TCGen.B = (c6767 a b) := tc_inv a b (p27292 a b)
theorem p27294 : (c6768 a b) * TCGen.eval a b TCGen.b = (c6293 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p8555 a b)) (p10010 a b)) (p25835 a b)) (p16083 a b)) (p27288 a b)) (p27290 a b)) (p27292 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p4101 a b)) (p4161 a b)) (p24933 a b)) rfl
theorem p27295 : (c6293 a b) * TCGen.eval a b TCGen.B = (c6768 a b) := tc_inv a b (p27294 a b)
theorem p27296 : (c4657 a b) * TCGen.eval a b TCGen.B = (c6769 a b) := rfl
theorem p27297 : (c6769 a b) * TCGen.eval a b TCGen.b = (c4657 a b) := tc_inv a b (p27296 a b)
theorem p27298 : (c6769 a b) * TCGen.eval a b TCGen.B = (c6770 a b) := rfl
theorem p27299 : (c6770 a b) * TCGen.eval a b TCGen.b = (c6769 a b) := tc_inv a b (p27298 a b)
theorem p27300 : (c6770 a b) * TCGen.eval a b TCGen.a = (c6771 a b) := rfl
theorem p27301 : (c6771 a b) * TCGen.eval a b TCGen.A = (c6770 a b) := tc_inv a b (p27300 a b)
theorem p27302 : (c6771 a b) * TCGen.eval a b TCGen.B = (c6772 a b) := rfl
theorem p27303 : (c6772 a b) * TCGen.eval a b TCGen.b = (c6771 a b) := tc_inv a b (p27302 a b)
theorem p27304 : (c6772 a b) * TCGen.eval a b TCGen.B = (c6293 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p987 a b)) (p24855 a b)) (p25835 a b)) (p27296 a b)) (p27298 a b)) (p27300 a b)) (p27302 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p546 a b)) (p24949 a b)) (p24933 a b)) rfl
theorem p27305 : (c6293 a b) * TCGen.eval a b TCGen.b = (c6772 a b) := tc_inv a b (p27304 a b)
theorem p27306 : (c1286 a b) * TCGen.eval a b TCGen.a = (c6773 a b) := rfl
theorem p27307 : (c6773 a b) * TCGen.eval a b TCGen.A = (c1286 a b) := tc_inv a b (p27306 a b)
theorem p27308 : (c6773 a b) * TCGen.eval a b TCGen.b = (c6774 a b) := rfl
theorem p27310 : (c6774 a b) * TCGen.eval a b TCGen.a = (c6775 a b) := rfl
theorem p27312 : (c6775 a b) * TCGen.eval a b TCGen.a = (c6776 a b) := rfl
theorem p27314 : (c6776 a b) * TCGen.eval a b TCGen.a = (c6777 a b) := rfl
theorem p27316 : (c6777 a b) * TCGen.eval a b TCGen.b = (c6778 a b) := rfl
theorem p27318 : (c6778 a b) * TCGen.eval a b TCGen.a = (c2998 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p489 a b)) (p490 a b)) (p4011 a b)) (p4006 a b)) (p3849 a b)) (p27306 a b)) (p27308 a b)) (p27310 a b)) (p27312 a b)) (p27314 a b)) (p27316 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p4101 a b)) (p9833 a b)) (p9831 a b)) rfl
theorem p27319 : (c2998 a b) * TCGen.eval a b TCGen.A = (c6778 a b) := tc_inv a b (p27318 a b)
theorem p27320 : (c6260 a b) * TCGen.eval a b TCGen.a = (c6779 a b) := rfl
theorem p27322 : (c6779 a b) * TCGen.eval a b TCGen.a = (c6780 a b) := rfl
theorem p27324 : (c6780 a b) * TCGen.eval a b TCGen.b = (c6781 a b) := rfl
theorem p27326 : (c6781 a b) * TCGen.eval a b TCGen.b = (c6782 a b) := rfl
theorem p27328 : (c6782 a b) * TCGen.eval a b TCGen.a = (c6293 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p489 a b)) (p487 a b)) (p822 a b)) (p8569 a b)) (p20955 a b)) (p9837 a b)) (p24808 a b)) (p27320 a b)) (p27322 a b)) (p27324 a b)) (p27326 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p4101 a b)) (p4161 a b)) (p24933 a b)) rfl
theorem p27329 : (c6293 a b) * TCGen.eval a b TCGen.A = (c6782 a b) := tc_inv a b (p27328 a b)
theorem p27330 : (c6252 a b) * TCGen.eval a b TCGen.a = (c6783 a b) := rfl
theorem p27332 : (c6783 a b) * TCGen.eval a b TCGen.a = (c6784 a b) := rfl
theorem p27334 : (c6784 a b) * TCGen.eval a b TCGen.B = (c6785 a b) := rfl
theorem p27336 : (c6785 a b) * TCGen.eval a b TCGen.B = (c6782 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p489 a b)) (p4022 a b)) (p825 a b)) (p8569 a b)) (p20955 a b)) (p21953 a b)) (p24780 a b)) (p27330 a b)) (p27332 a b)) (p27334 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p546 a b)) (p24949 a b)) (p24933 a b)) (p27329 a b)) rfl
theorem p27337 : (c6782 a b) * TCGen.eval a b TCGen.b = (c6785 a b) := tc_inv a b (p27336 a b)
theorem p27338 : (c5219 a b) * TCGen.eval a b TCGen.a = (c6786 a b) := rfl
theorem p27340 : (c6786 a b) * TCGen.eval a b TCGen.B = (c6787 a b) := rfl
theorem p27342 : (c6787 a b) * TCGen.eval a b TCGen.a = (c6788 a b) := rfl
theorem p27344 : (c6788 a b) * TCGen.eval a b TCGen.b = (c6789 a b) := rfl
theorem p27346 : (c6789 a b) * TCGen.eval a b TCGen.a = (c6790 a b) := rfl
theorem p27348 : (c6790 a b) * TCGen.eval a b TCGen.B = (c6791 a b) := rfl
theorem p27349 : (c6791 a b) * TCGen.eval a b TCGen.b = (c6790 a b) := tc_inv a b (p27348 a b)
theorem p27350 : (c6791 a b) * TCGen.eval a b TCGen.a = (c6313 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p8555 a b)) (p3766 a b)) (p25822 a b)) (p18871 a b)) (p18873 a b)) (p27338 a b)) (p27340 a b)) (p27342 a b)) (p27344 a b)) (p27346 a b)) (p27348 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p546 a b)) (p548 a b)) (p25023 a b)) rfl
theorem p27351 : (c6313 a b) * TCGen.eval a b TCGen.A = (c6791 a b) := tc_inv a b (p27350 a b)
theorem p27352 : (c6243 a b) * TCGen.eval a b TCGen.b = (c6792 a b) := rfl
theorem p27354 : (c6792 a b) * TCGen.eval a b TCGen.A = (c6793 a b) := rfl
theorem p27356 : (c6793 a b) * TCGen.eval a b TCGen.b = (c6794 a b) := rfl
theorem p27357 : (c6794 a b) * TCGen.eval a b TCGen.B = (c6793 a b) := tc_inv a b (p27356 a b)
theorem p27358 : (c6794 a b) * TCGen.eval a b TCGen.a = (c6795 a b) := rfl
theorem p27359 : (c6795 a b) * TCGen.eval a b TCGen.A = (c6794 a b) := tc_inv a b (p27358 a b)
theorem p27360 : (c6795 a b) * TCGen.eval a b TCGen.b = (c6796 a b) := rfl
theorem p27361 : (c6796 a b) * TCGen.eval a b TCGen.B = (c6795 a b) := tc_inv a b (p27360 a b)
theorem p27362 : (c6796 a b) * TCGen.eval a b TCGen.A = (c6797 a b) := rfl
theorem p27363 : (c6797 a b) * TCGen.eval a b TCGen.a = (c6796 a b) := tc_inv a b (p27362 a b)
theorem p27364 : (c6797 a b) * TCGen.eval a b TCGen.b = (c6254 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p8555 a b)) (p10764 a b)) (p24860 a b)) (p25517 a b)) (p27352 a b)) (p27354 a b)) (p27356 a b)) (p27358 a b)) (p27360 a b)) (p27362 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p4101 a b)) (p4103 a b)) (p24794 a b)) (p24790 a b)) rfl
theorem p27365 : (c6254 a b) * TCGen.eval a b TCGen.B = (c6797 a b) := tc_inv a b (p27364 a b)
theorem p27366 : (c6457 a b) * TCGen.eval a b TCGen.A = (c6798 a b) := rfl
theorem p27368 : (c6798 a b) * TCGen.eval a b TCGen.B = (c6799 a b) := rfl
theorem p27370 : (c6799 a b) * TCGen.eval a b TCGen.a = (c6800 a b) := rfl
theorem p27372 : (c6800 a b) * TCGen.eval a b TCGen.b = (c6801 a b) := rfl
theorem p27374 : (c6801 a b) * TCGen.eval a b TCGen.A = (c1408 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p8555 a b)) (p10764 a b)) (p21846 a b)) (p25625 a b)) (p25917 a b)) (p27366 a b)) (p27368 a b)) (p27370 a b)) (p27372 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p546 a b)) (p3831 a b)) (p24964 a b)) (p24967 a b)) (p24969 a b)) rfl
theorem p27376 : (c380 a b) * TCGen.eval a b TCGen.b = (c6802 a b) := rfl
theorem p27377 : (c6802 a b) * TCGen.eval a b TCGen.B = (c380 a b) := tc_inv a b (p27376 a b)
theorem p27378 : (c6802 a b) * TCGen.eval a b TCGen.b = (c6803 a b) := rfl
theorem p27379 : (c6803 a b) * TCGen.eval a b TCGen.B = (c6802 a b) := tc_inv a b (p27378 a b)
theorem p27380 : (c6803 a b) * TCGen.eval a b TCGen.b = (c6804 a b) := rfl
theorem p27381 : (c6804 a b) * TCGen.eval a b TCGen.B = (c6803 a b) := tc_inv a b (p27380 a b)
theorem p27382 : (c6804 a b) * TCGen.eval a b TCGen.a = (c6805 a b) := rfl
theorem p27383 : (c6805 a b) * TCGen.eval a b TCGen.A = (c6804 a b) := tc_inv a b (p27382 a b)
theorem p27384 : (c6805 a b) * TCGen.eval a b TCGen.b = (c6806 a b) := rfl
theorem p27385 : (c6806 a b) * TCGen.eval a b TCGen.B = (c6805 a b) := tc_inv a b (p27384 a b)
theorem p27386 : (c6806 a b) * TCGen.eval a b TCGen.b = (c6313 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p8555 a b)) (p10010 a b)) (p24854 a b)) (p985 a b)) (p27376 a b)) (p27378 a b)) (p27380 a b)) (p27382 a b)) (p27384 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p4101 a b)) (p4161 a b)) (p24950 a b)) (p548 a b)) (p25023 a b)) rfl
theorem p27387 : (c6313 a b) * TCGen.eval a b TCGen.B = (c6806 a b) := tc_inv a b (p27386 a b)
theorem p27388 : (c5418 a b) * TCGen.eval a b TCGen.B = (c6807 a b) := rfl
theorem p27389 : (c6807 a b) * TCGen.eval a b TCGen.b = (c5418 a b) := tc_inv a b (p27388 a b)
theorem p27390 : (c6807 a b) * TCGen.eval a b TCGen.a = (c6808 a b) := rfl
theorem p27391 : (c6808 a b) * TCGen.eval a b TCGen.A = (c6807 a b) := tc_inv a b (p27390 a b)
theorem p27392 : (c6808 a b) * TCGen.eval a b TCGen.B = (c6809 a b) := rfl
theorem p27393 : (c6809 a b) * TCGen.eval a b TCGen.b = (c6808 a b) := tc_inv a b (p27392 a b)
theorem p27394 : (c6809 a b) * TCGen.eval a b TCGen.B = (c3357 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p8553 a b)) (p987 a b)) (p24855 a b)) (p10009 a b)) (p3766 a b)) (p25822 a b)) (p21015 a b)) (p27388 a b)) (p27390 a b)) (p27392 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c210 a b)) (p546 a b)) (p24949 a b)) (p4162 a b)) (p9833 a b)) (p10840 a b)) rfl
theorem p27395 : (c3357 a b) * TCGen.eval a b TCGen.b = (c6809 a b) := tc_inv a b (p27394 a b)
theorem p27399 : (c379 a b) * TCGen.eval a b TCGen.B = (c6811 a b) := rfl
theorem p27400 : (c6811 a b) * TCGen.eval a b TCGen.b = (c379 a b) := tc_inv a b (p27399 a b)
theorem p27402 : (c6302 a b) * TCGen.eval a b TCGen.B = (c6812 a b) := rfl
theorem p27403 : (c6812 a b) * TCGen.eval a b TCGen.b = (c6302 a b) := tc_inv a b (p27402 a b)
theorem p27408 : (c213 a b) * TCGen.eval a b TCGen.b = (c6814 a b) := rfl
theorem p27409 : (c6814 a b) * TCGen.eval a b TCGen.B = (c213 a b) := tc_inv a b (p27408 a b)
theorem p27411 : (c6308 a b) * TCGen.eval a b TCGen.B = (c6815 a b) := rfl
theorem p27413 : (c6815 a b) * TCGen.eval a b TCGen.a = (c6772 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p24964 a b)) (p25011 a b)) (p27411 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p24949 a b)) (p24933 a b)) (p27305 a b)) rfl
theorem p27414 : (c6772 a b) * TCGen.eval a b TCGen.A = (c6815 a b) := tc_inv a b (p27413 a b)
theorem p27415 : (c3386 a b) * TCGen.eval a b TCGen.a = (c6816 a b) := rfl
theorem p27416 : (c6816 a b) * TCGen.eval a b TCGen.A = (c3386 a b) := tc_inv a b (p27415 a b)
theorem p27417 : (c6816 a b) * TCGen.eval a b TCGen.a = (c6817 a b) := rfl
theorem p27418 : (c6817 a b) * TCGen.eval a b TCGen.A = (c6816 a b) := tc_inv a b (p27417 a b)
theorem p27419 : (c6817 a b) * TCGen.eval a b TCGen.B = (c6818 a b) := rfl
theorem p27420 : (c6818 a b) * TCGen.eval a b TCGen.b = (c6817 a b) := tc_inv a b (p27419 a b)
theorem p27421 : (c6818 a b) * TCGen.eval a b TCGen.a = (c6819 a b) := rfl
theorem p27422 : (c6819 a b) * TCGen.eval a b TCGen.A = (c6818 a b) := tc_inv a b (p27421 a b)
theorem p27423 : (c6819 a b) * TCGen.eval a b TCGen.a = (c6785 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p4173 a b)) (p10939 a b)) (p27415 a b)) (p27417 a b)) (p27419 a b)) (p27421 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p24949 a b)) (p24933 a b)) (p27329 a b)) (p27337 a b)) rfl
theorem p27424 : (c6785 a b) * TCGen.eval a b TCGen.A = (c6819 a b) := tc_inv a b (p27423 a b)
theorem p27425 : (c3625 a b) * TCGen.eval a b TCGen.b = (c6302 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p3846 a b)) (p4172 a b)) (p12156 a b)) (p12171 a b)) (p11774 a b)) (p11772 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p547 a b)) (p4101 a b)) (p9833 a b)) (p24996 a b)) rfl
theorem p27426 : (c3625 a b) = (c6812 a b) := tc_col_i a b (p27425 a b) (p27402 a b) rfl
theorem p27427 : (c6812 a b) = (c3625 a b) := tc_sym (p27426 a b)
theorem p27428 : (c3625 a b) = (c6812 a b) := tc_sym (p27427 a b)
theorem p27429 : (c3625 a b) * TCGen.eval a b TCGen.b = (c6302 a b) := tc_cong a b (p27428 a b) (p27403 a b) rfl
theorem p27431 : (c6420 a b) * TCGen.eval a b TCGen.B = (c6820 a b) := rfl
theorem p27432 : (c6820 a b) * TCGen.eval a b TCGen.b = (c6420 a b) := tc_inv a b (p27431 a b)
theorem p27433 : (c6820 a b) * TCGen.eval a b TCGen.a = (c6809 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p24964 a b)) (p4169 a b)) (p12156 a b)) (p25676 a b)) (p27431 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p24949 a b)) (p4162 a b)) (p9833 a b)) (p10840 a b)) (p27395 a b)) rfl
theorem p27434 : (c6809 a b) * TCGen.eval a b TCGen.A = (c6820 a b) := tc_inv a b (p27433 a b)
theorem p27435 : (c6314 a b) * TCGen.eval a b TCGen.a = (c6821 a b) := rfl
theorem p27437 : (c6821 a b) * TCGen.eval a b TCGen.a = (c6822 a b) := rfl
theorem p27439 : (c6822 a b) * TCGen.eval a b TCGen.B = (c6823 a b) := rfl
theorem p27441 : (c6823 a b) * TCGen.eval a b TCGen.a = (c6824 a b) := rfl
theorem p27443 : (c6824 a b) * TCGen.eval a b TCGen.a = (c6825 a b) := rfl
theorem p27444 : (c6825 a b) * TCGen.eval a b TCGen.A = (c6824 a b) := tc_inv a b (p27443 a b)
theorem p27445 : (c6825 a b) * TCGen.eval a b TCGen.a = (c6826 a b) := rfl
theorem p27446 : (c6826 a b) * TCGen.eval a b TCGen.A = (c6825 a b) := tc_inv a b (p27445 a b)
theorem p27447 : (c6826 a b) * TCGen.eval a b TCGen.B = (c6827 a b) := rfl
theorem p27448 : (c6827 a b) * TCGen.eval a b TCGen.b = (c6826 a b) := tc_inv a b (p27447 a b)
theorem p27449 : (c6827 a b) * TCGen.eval a b TCGen.a = (c6782 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p4173 a b)) (p11883 a b)) (p25023 a b)) (p25025 a b)) (p27435 a b)) (p27437 a b)) (p27439 a b)) (p27441 a b)) (p27443 a b)) (p27445 a b)) (p27447 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p24949 a b)) (p24933 a b)) (p27329 a b)) rfl
theorem p27450 : (c6782 a b) * TCGen.eval a b TCGen.A = (c6827 a b) := tc_inv a b (p27449 a b)
theorem p27451 : (c6240 a b) * TCGen.eval a b TCGen.b = (c6828 a b) := rfl
theorem p27452 : (c6828 a b) * TCGen.eval a b TCGen.B = (c6240 a b) := tc_inv a b (p27451 a b)
theorem p27453 : (c6828 a b) * TCGen.eval a b TCGen.A = (c6829 a b) := rfl
theorem p27454 : (c6829 a b) * TCGen.eval a b TCGen.a = (c6828 a b) := tc_inv a b (p27453 a b)
theorem p27455 : (c6828 a b) * TCGen.eval a b TCGen.a = (c6830 a b) := rfl
theorem p27456 : (c6830 a b) * TCGen.eval a b TCGen.A = (c6828 a b) := tc_inv a b (p27455 a b)
theorem p27457 : (c6830 a b) * TCGen.eval a b TCGen.b = (c6831 a b) := rfl
theorem p27458 : (c6831 a b) * TCGen.eval a b TCGen.B = (c6830 a b) := tc_inv a b (p27457 a b)
theorem p27459 : (c6831 a b) * TCGen.eval a b TCGen.A = (c6832 a b) := rfl
theorem p27460 : (c6832 a b) * TCGen.eval a b TCGen.a = (c6831 a b) := tc_inv a b (p27459 a b)
theorem p27461 : (c6832 a b) * TCGen.eval a b TCGen.a = (c1407 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p4173 a b)) (p24747 a b)) (p27287 a b)) (p27286 a b)) (p24749 a b)) (p27451 a b)) (p27453 a b)) (p27454 a b)) (p27455 a b)) (p27457 a b)) (p27459 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p24964 a b)) (p24967 a b)) rfl
theorem p27462 : (c6831 a b) = (c1407 a b) := tc_col a b rfl (p27460 a b) (p27461 a b)
theorem p27463 : (c1407 a b) = (c6831 a b) := tc_sym (p27462 a b)
theorem p27464 : (c6831 a b) = (c1407 a b) := tc_sym (p27463 a b)
theorem p27465 : (c1407 a b) = (c6831 a b) := tc_sym (p27464 a b)
theorem p27466 : (c1407 a b) * TCGen.eval a b TCGen.A = (c6832 a b) := tc_cong a b (p27465 a b) (p27459 a b) rfl
theorem p27467 : (c6832 a b) * TCGen.eval a b TCGen.a = (c1407 a b) := tc_inv a b (p27466 a b)
theorem p27468 : (c1407 a b) = (c6831 a b) := tc_sym (p27464 a b)
theorem p27469 : (c1406 a b) = (c6830 a b) := tc_col a b (p27468 a b) (p4224 a b) (p27458 a b)
theorem p27470 : (c6830 a b) = (c1406 a b) := tc_sym (p27469 a b)
theorem p27471 : (c1406 a b) = (c6830 a b) := tc_sym (p27470 a b)
theorem p27472 : (c1406 a b) * TCGen.eval a b TCGen.A = (c6828 a b) := tc_cong a b (p27471 a b) (p27456 a b) rfl
theorem p27473 : (c6828 a b) * TCGen.eval a b TCGen.a = (c1406 a b) := tc_inv a b (p27472 a b)
theorem p27474 : (c6239 a b) * TCGen.eval a b TCGen.b = (c6833 a b) := rfl
theorem p27475 : (c6833 a b) * TCGen.eval a b TCGen.B = (c6239 a b) := tc_inv a b (p27474 a b)
theorem p27476 : (c6833 a b) * TCGen.eval a b TCGen.a = (c6834 a b) := rfl
theorem p27477 : (c6834 a b) * TCGen.eval a b TCGen.A = (c6833 a b) := tc_inv a b (p27476 a b)
theorem p27478 : (c6834 a b) * TCGen.eval a b TCGen.a = (c6835 a b) := rfl
theorem p27479 : (c6835 a b) * TCGen.eval a b TCGen.A = (c6834 a b) := tc_inv a b (p27478 a b)
theorem p27480 : (c6835 a b) * TCGen.eval a b TCGen.b = (c6836 a b) := rfl
theorem p27481 : (c6836 a b) * TCGen.eval a b TCGen.B = (c6835 a b) := tc_inv a b (p27480 a b)
theorem p27482 : (c6836 a b) * TCGen.eval a b TCGen.b = (c6837 a b) := rfl
theorem p27483 : (c6837 a b) * TCGen.eval a b TCGen.B = (c6836 a b) := tc_inv a b (p27482 a b)
theorem p27484 : (c6837 a b) * TCGen.eval a b TCGen.a = (c6838 a b) := rfl
theorem p27485 : (c6838 a b) * TCGen.eval a b TCGen.A = (c6837 a b) := tc_inv a b (p27484 a b)
theorem p27486 : (c6838 a b) * TCGen.eval a b TCGen.a = (c3264 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p4173 a b)) (p24747 a b)) (p27474 a b)) (p27476 a b)) (p27478 a b)) (p27480 a b)) (p27482 a b)) (p27484 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p547 a b)) (p4101 a b)) (p9833 a b)) (p9831 a b)) (p9829 a b)) (p10607 a b)) rfl
theorem p27487 : (c3264 a b) * TCGen.eval a b TCGen.A = (c6838 a b) := tc_inv a b (p27486 a b)
theorem p27488 : (c6816 a b) * TCGen.eval a b TCGen.B = (c4074 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p4173 a b)) (p10939 a b)) (p10937 a b)) (p10936 a b)) (p27415 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p3846 a b)) (p11856 a b)) (p3562 a b)) (p3561 a b)) (p11869 a b)) (p13886 a b)) (p13884 a b)) (p13883 a b)) rfl
theorem p27489 : (c4074 a b) * TCGen.eval a b TCGen.b = (c6816 a b) := tc_inv a b (p27488 a b)
theorem p27490 : (c3386 a b) * TCGen.eval a b TCGen.B = (c6839 a b) := rfl
theorem p27491 : (c6839 a b) * TCGen.eval a b TCGen.b = (c3386 a b) := tc_inv a b (p27490 a b)
theorem p27492 : (c6839 a b) * TCGen.eval a b TCGen.a = (c6840 a b) := rfl
theorem p27494 : (c6840 a b) * TCGen.eval a b TCGen.a = (c6841 a b) := rfl
theorem p27496 : (c6841 a b) * TCGen.eval a b TCGen.B = (c6842 a b) := rfl
theorem p27498 : (c6842 a b) * TCGen.eval a b TCGen.B = (c6843 a b) := rfl
theorem p27499 : (c6843 a b) * TCGen.eval a b TCGen.b = (c6842 a b) := tc_inv a b (p27498 a b)
theorem p27500 : (c6843 a b) * TCGen.eval a b TCGen.a = (c6844 a b) := rfl
theorem p27501 : (c6844 a b) * TCGen.eval a b TCGen.A = (c6843 a b) := tc_inv a b (p27500 a b)
theorem p27502 : (c6844 a b) * TCGen.eval a b TCGen.a = (c6845 a b) := rfl
theorem p27503 : (c6845 a b) * TCGen.eval a b TCGen.A = (c6844 a b) := tc_inv a b (p27502 a b)
theorem p27504 : (c6845 a b) * TCGen.eval a b TCGen.B = (c3259 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p4173 a b)) (p10939 a b)) (p27490 a b)) (p27492 a b)) (p27494 a b)) (p27496 a b)) (p27498 a b)) (p27500 a b)) (p27502 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p24949 a b)) (p4162 a b)) (p9833 a b)) (p9831 a b)) (p10593 a b)) rfl
theorem p27505 : (c3259 a b) * TCGen.eval a b TCGen.b = (c6845 a b) := tc_inv a b (p27504 a b)
theorem p27506 : (c1414 a b) * TCGen.eval a b TCGen.B = (c6846 a b) := rfl
theorem p27507 : (c6846 a b) * TCGen.eval a b TCGen.b = (c1414 a b) := tc_inv a b (p27506 a b)
theorem p27508 : (c6846 a b) * TCGen.eval a b TCGen.a = (c6847 a b) := rfl
theorem p27509 : (c6847 a b) * TCGen.eval a b TCGen.A = (c6846 a b) := tc_inv a b (p27508 a b)
theorem p27510 : (c6847 a b) * TCGen.eval a b TCGen.b = (c6848 a b) := rfl
theorem p27511 : (c6848 a b) * TCGen.eval a b TCGen.B = (c6847 a b) := tc_inv a b (p27510 a b)
theorem p27512 : (c6848 a b) * TCGen.eval a b TCGen.a = (c6849 a b) := rfl
theorem p27513 : (c6849 a b) * TCGen.eval a b TCGen.A = (c6848 a b) := tc_inv a b (p27512 a b)
theorem p27514 : (c6849 a b) * TCGen.eval a b TCGen.B = (c6850 a b) := rfl
theorem p27515 : (c6850 a b) * TCGen.eval a b TCGen.b = (c6849 a b) := tc_inv a b (p27514 a b)
theorem p27516 : (c6850 a b) * TCGen.eval a b TCGen.a = (c6768 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p3846 a b)) (p3677 a b)) (p3790 a b)) (p3662 a b)) (p3797 a b)) (p7441 a b)) (p27506 a b)) (p27508 a b)) (p27510 a b)) (p27512 a b)) (p27514 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p24949 a b)) (p24933 a b)) (p27295 a b)) rfl
theorem p27517 : (c6768 a b) * TCGen.eval a b TCGen.A = (c6850 a b) := tc_inv a b (p27516 a b)
theorem p27518 : (c3661 a b) * TCGen.eval a b TCGen.b = (c6851 a b) := rfl
theorem p27519 : (c6851 a b) * TCGen.eval a b TCGen.B = (c3661 a b) := tc_inv a b (p27518 a b)
theorem p27520 : (c6851 a b) * TCGen.eval a b TCGen.A = (c6852 a b) := rfl
theorem p27522 : (c6852 a b) * TCGen.eval a b TCGen.b = (c6043 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p3846 a b)) (p11856 a b)) (p11869 a b)) (p12172 a b)) (p27518 a b)) (p27520 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p547 a b)) (p8553 a b)) (p987 a b)) (p8622 a b)) (p8618 a b)) (p8577 a b)) (p13791 a b)) (p24215 a b)) rfl
theorem p27523 : (c6043 a b) * TCGen.eval a b TCGen.B = (c6852 a b) := tc_inv a b (p27522 a b)
theorem p27524 : (c3638 a b) * TCGen.eval a b TCGen.a = (c6853 a b) := rfl
theorem p27526 : (c6853 a b) * TCGen.eval a b TCGen.b = (c6854 a b) := rfl
theorem p27528 : (c6854 a b) * TCGen.eval a b TCGen.A = (c6855 a b) := rfl
theorem p27530 : (c6855 a b) * TCGen.eval a b TCGen.B = (c6856 a b) := rfl
theorem p27532 : (c6856 a b) * TCGen.eval a b TCGen.a = (c3575 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p3846 a b)) (p11856 a b)) (p3563 a b)) (p3565 a b)) (p11472 a b)) (p11470 a b)) (p11802 a b)) (p27524 a b)) (p27526 a b)) (p27528 a b)) (p27530 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p24949 a b)) (p24944 a b)) (p24973 a b)) rfl
theorem p27533 : (c3575 a b) * TCGen.eval a b TCGen.A = (c6856 a b) := tc_inv a b (p27532 a b)
theorem p27534 : (c6309 a b) * TCGen.eval a b TCGen.b = (c6857 a b) := rfl
theorem p27536 : (c6857 a b) * TCGen.eval a b TCGen.b = (c6858 a b) := rfl
theorem p27537 : (c6858 a b) * TCGen.eval a b TCGen.B = (c6857 a b) := tc_inv a b (p27536 a b)
theorem p27538 : (c6858 a b) * TCGen.eval a b TCGen.a = (c6859 a b) := rfl
theorem p27539 : (c6859 a b) * TCGen.eval a b TCGen.A = (c6858 a b) := tc_inv a b (p27538 a b)
theorem p27540 : (c6859 a b) * TCGen.eval a b TCGen.b = (c6767 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p3831 a b)) (p3846 a b)) (p4172 a b)) (p4170 a b)) (p25011 a b)) (p25013 a b)) (p27534 a b)) (p27536 a b)) (p27538 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c211 a b)) (p547 a b)) (p4101 a b)) (p4161 a b)) (p24933 a b)) (p27295 a b)) (p27293 a b)) rfl
theorem p27541 : (c6767 a b) * TCGen.eval a b TCGen.B = (c6859 a b) := tc_inv a b (p27540 a b)
theorem p27542 : (c6308 a b) * TCGen.eval a b TCGen.a = (c6860 a b) := rfl
theorem p27544 : (c6772 a b) * TCGen.eval a b TCGen.a = (c6861 a b) := rfl
theorem p27545 : (c6861 a b) * TCGen.eval a b TCGen.A = (c6772 a b) := tc_inv a b (p27544 a b)
theorem p27547 : (c6815 a b) * TCGen.eval a b TCGen.B = (c6862 a b) := rfl
theorem p27548 : (c6862 a b) * TCGen.eval a b TCGen.b = (c6815 a b) := tc_inv a b (p27547 a b)
theorem p27550 : (c6814 a b) * TCGen.eval a b TCGen.b = (c6313 a b) := tc_ded a b [TCGen.b, TCGen.b] [TCGen.B] [TCGen.b] TCGen.b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p550 a b)) (p27408 a b)) (path_step a b (path_nil a b (c212 a b)) (p25023 a b)) rfl
theorem p27551 : (c6814 a b) = (c6806 a b) := tc_col_i a b (p27550 a b) (p27387 a b) rfl
theorem p27552 : (c6806 a b) = (c6814 a b) := tc_sym (p27551 a b)
theorem p27553 : (c6814 a b) = (c6806 a b) := tc_sym (p27552 a b)
theorem p27554 : (c6806 a b) = (c6814 a b) := tc_sym (p27553 a b)
theorem p27555 : (c6805 a b) = (c213 a b) := tc_col a b (p27554 a b) (p27385 a b) (p27409 a b)
theorem p27556 : (c213 a b) = (c6805 a b) := tc_sym (p27555 a b)
theorem p27557 : (c6805 a b) = (c213 a b) := tc_sym (p27556 a b)
theorem p27558 : (c213 a b) = (c6805 a b) := tc_sym (p27557 a b)
theorem p27559 : (c379 a b) = (c6804 a b) := tc_col a b (p27558 a b) (p23290 a b) (p27383 a b)
theorem p27560 : (c6804 a b) = (c379 a b) := tc_sym (p27559 a b)
theorem p27561 : (c213 a b) = (c6805 a b) := tc_sym (p27557 a b)
theorem p27562 : (c213 a b) * TCGen.eval a b TCGen.b = (c6806 a b) := tc_cong a b (p27561 a b) (p27384 a b) rfl
theorem p27563 : (c6806 a b) * TCGen.eval a b TCGen.B = (c213 a b) := tc_inv a b (p27562 a b)
theorem p27564 : (c379 a b) = (c6804 a b) := tc_sym (p27560 a b)
theorem p27565 : (c6811 a b) = (c6803 a b) := tc_col a b (p27564 a b) (p27399 a b) (p27381 a b)
theorem p27566 : (c6803 a b) = (c6811 a b) := tc_sym (p27565 a b)
theorem p27567 : (c6811 a b) = (c6803 a b) := tc_sym (p27566 a b)
theorem p27568 : (c6803 a b) = (c6811 a b) := tc_sym (p27567 a b)
theorem p27569 : (c6803 a b) * TCGen.eval a b TCGen.b = (c379 a b) := tc_cong a b (p27568 a b) (p27400 a b) rfl
theorem p27570 : (c379 a b) * TCGen.eval a b TCGen.B = (c6803 a b) := tc_inv a b (p27569 a b)
theorem p27571 : (c5733 a b) * TCGen.eval a b TCGen.b = (c6791 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p24949 a b)) (p24944 a b)) (p24971 a b)) (p22945 a b)) (path_step a b (path_step a b (path_nil a b (c212 a b)) (p25023 a b)) (p27351 a b)) rfl
theorem p27572 : (c6791 a b) * TCGen.eval a b TCGen.B = (c5733 a b) := tc_inv a b (p27571 a b)
theorem p27573 : (c1322 a b) * TCGen.eval a b TCGen.a = (c6863 a b) := rfl
theorem p27574 : (c6863 a b) * TCGen.eval a b TCGen.A = (c1322 a b) := tc_inv a b (p27573 a b)
theorem p27575 : (c6863 a b) * TCGen.eval a b TCGen.a = (c6864 a b) := rfl
theorem p27577 : (c6864 a b) * TCGen.eval a b TCGen.b = (c6865 a b) := rfl
theorem p27578 : (c6865 a b) * TCGen.eval a b TCGen.B = (c6864 a b) := tc_inv a b (p27577 a b)
theorem p27579 : (c6865 a b) * TCGen.eval a b TCGen.a = (c6791 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p3831 a b)) (p3846 a b)) (p3677 a b)) (p3559 a b)) (p3941 a b)) (p27573 a b)) (p27575 a b)) (p27577 a b)) (path_step a b (path_step a b (path_nil a b (c212 a b)) (p25023 a b)) (p27351 a b)) rfl
theorem p27580 : (c6791 a b) * TCGen.eval a b TCGen.A = (c6865 a b) := tc_inv a b (p27579 a b)
theorem p27581 : (c6860 a b) * TCGen.eval a b TCGen.B = (c6866 a b) := rfl
theorem p27583 : (c6866 a b) * TCGen.eval a b TCGen.a = (c6867 a b) := rfl
theorem p27584 : (c6867 a b) * TCGen.eval a b TCGen.A = (c6866 a b) := tc_inv a b (p27583 a b)
theorem p27585 : (c6867 a b) * TCGen.eval a b TCGen.a = (c5474 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p3831 a b)) (p24964 a b)) (p25011 a b)) (p27542 a b)) (p27581 a b)) (p27583 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p550 a b)) (p23290 a b)) (p981 a b)) (p21219 a b)) rfl
theorem p27586 : (c5474 a b) * TCGen.eval a b TCGen.A = (c6867 a b) := tc_inv a b (p27585 a b)
theorem p27587 : (c3961 a b) * TCGen.eval a b TCGen.b = (c6868 a b) := rfl
theorem p27588 : (c6868 a b) * TCGen.eval a b TCGen.B = (c3961 a b) := tc_inv a b (p27587 a b)
theorem p27589 : (c6868 a b) * TCGen.eval a b TCGen.b = (c6869 a b) := rfl
theorem p27590 : (c6869 a b) * TCGen.eval a b TCGen.B = (c6868 a b) := tc_inv a b (p27589 a b)
theorem p27591 : (c6869 a b) * TCGen.eval a b TCGen.a = (c6806 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p24949 a b)) (p4162 a b)) (p4103 a b)) (p4105 a b)) (p25043 a b)) (p13073 a b)) (p27587 a b)) (p27589 a b)) (path_step a b (path_step a b (path_nil a b (c212 a b)) (p25023 a b)) (p27387 a b)) rfl
theorem p27592 : (c6806 a b) * TCGen.eval a b TCGen.A = (c6869 a b) := tc_inv a b (p27591 a b)
theorem p27593 : (c3960 a b) * TCGen.eval a b TCGen.B = (c6869 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p547 a b)) (p4101 a b)) (p4103 a b)) (p24794 a b)) (p13075 a b)) (p13073 a b)) (p13071 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p550 a b)) (p27562 a b)) (p27592 a b)) rfl
theorem p27594 : (c6869 a b) * TCGen.eval a b TCGen.b = (c3960 a b) := tc_inv a b (p27593 a b)
theorem p27595 : (c6806 a b) * TCGen.eval a b TCGen.a = (c6870 a b) := rfl
theorem p27598 : (c3021 a b) * TCGen.eval a b TCGen.a = (c6871 a b) := rfl
theorem p27599 : (c6871 a b) * TCGen.eval a b TCGen.A = (c3021 a b) := tc_inv a b (p27598 a b)
theorem p27600 : (c6871 a b) * TCGen.eval a b TCGen.b = (c6872 a b) := rfl
theorem p27602 : (c6872 a b) * TCGen.eval a b TCGen.a = (c6873 a b) := rfl
theorem p27603 : (c6873 a b) * TCGen.eval a b TCGen.A = (c6872 a b) := tc_inv a b (p27602 a b)
theorem p27604 : (c6873 a b) * TCGen.eval a b TCGen.a = (c6874 a b) := rfl
theorem p27605 : (c6874 a b) * TCGen.eval a b TCGen.A = (c6873 a b) := tc_inv a b (p27604 a b)
theorem p27606 : (c6874 a b) * TCGen.eval a b TCGen.a = (c6875 a b) := rfl
theorem p27607 : (c6875 a b) * TCGen.eval a b TCGen.A = (c6874 a b) := tc_inv a b (p27606 a b)
theorem p27608 : (c6875 a b) * TCGen.eval a b TCGen.b = (c6876 a b) := rfl
theorem p27609 : (c6876 a b) * TCGen.eval a b TCGen.B = (c6875 a b) := tc_inv a b (p27608 a b)
theorem p27610 : (c6876 a b) * TCGen.eval a b TCGen.a = (c6865 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p3831 a b)) (p4173 a b)) (p24747 a b)) (p24749 a b)) (p24751 a b)) (p27598 a b)) (p27600 a b)) (p27602 a b)) (p27604 a b)) (p27606 a b)) (p27608 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p25023 a b)) (p27351 a b)) (p27580 a b)) rfl
theorem p27611 : (c6865 a b) * TCGen.eval a b TCGen.A = (c6876 a b) := tc_inv a b (p27610 a b)
theorem p27612 : (c6817 a b) * TCGen.eval a b TCGen.a = (c3385 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p3831 a b)) (p4173 a b)) (p10939 a b)) (p27415 a b)) (p27417 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p550 a b)) (p23290 a b)) (p981 a b)) (p3334 a b)) (p554 a b)) (p556 a b)) (p2750 a b)) (p2747 a b)) (p10934 a b)) rfl
theorem p27613 : (c3385 a b) * TCGen.eval a b TCGen.A = (c6817 a b) := tc_inv a b (p27612 a b)
theorem p27614 : (c3735 a b) * TCGen.eval a b TCGen.b = (c6877 a b) := rfl
theorem p27615 : (c6877 a b) * TCGen.eval a b TCGen.B = (c3735 a b) := tc_inv a b (p27614 a b)
theorem p27616 : (c6877 a b) * TCGen.eval a b TCGen.b = (c6878 a b) := rfl
theorem p27618 : (c6878 a b) * TCGen.eval a b TCGen.a = (c6879 a b) := rfl
theorem p27619 : (c6879 a b) * TCGen.eval a b TCGen.A = (c6878 a b) := tc_inv a b (p27618 a b)
theorem p27620 : (c6879 a b) * TCGen.eval a b TCGen.a = (c6880 a b) := rfl
theorem p27621 : (c6880 a b) * TCGen.eval a b TCGen.A = (c6879 a b) := tc_inv a b (p27620 a b)
theorem p27622 : (c6880 a b) * TCGen.eval a b TCGen.b = (c6881 a b) := rfl
theorem p27623 : (c6881 a b) * TCGen.eval a b TCGen.B = (c6880 a b) := tc_inv a b (p27622 a b)
theorem p27624 : (c6881 a b) * TCGen.eval a b TCGen.b = (c6882 a b) := rfl
theorem p27625 : (c6882 a b) * TCGen.eval a b TCGen.B = (c6881 a b) := tc_inv a b (p27624 a b)
theorem p27626 : (c6882 a b) * TCGen.eval a b TCGen.a = (c6869 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p3831 a b)) (p3846 a b)) (p4172 a b)) (p12156 a b)) (p12363 a b)) (p27614 a b)) (p27616 a b)) (p27618 a b)) (p27620 a b)) (p27622 a b)) (p27624 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p25023 a b)) (p27387 a b)) (p27592 a b)) rfl
theorem p27627 : (c6869 a b) * TCGen.eval a b TCGen.A = (c6882 a b) := tc_inv a b (p27626 a b)
theorem p27628 : (c6815 a b) * TCGen.eval a b TCGen.A = (c6883 a b) := rfl
theorem p27629 : (c6883 a b) * TCGen.eval a b TCGen.a = (c6815 a b) := tc_inv a b (p27628 a b)
theorem p27631 : (c3734 a b) * TCGen.eval a b TCGen.B = (c6884 a b) := rfl
theorem p27632 : (c6884 a b) * TCGen.eval a b TCGen.b = (c3734 a b) := tc_inv a b (p27631 a b)
theorem p27633 : (c6884 a b) * TCGen.eval a b TCGen.a = (c6885 a b) := rfl
theorem p27635 : (c6885 a b) * TCGen.eval a b TCGen.a = (c6886 a b) := rfl
theorem p27637 : (c6886 a b) * TCGen.eval a b TCGen.B = (c6887 a b) := rfl
theorem p27638 : (c6887 a b) * TCGen.eval a b TCGen.b = (c6886 a b) := tc_inv a b (p27637 a b)
theorem p27639 : (c6887 a b) * TCGen.eval a b TCGen.B = (c6882 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p3831 a b)) (p24964 a b)) (p4169 a b)) (p12156 a b)) (p12363 a b)) (p12361 a b)) (p27631 a b)) (p27633 a b)) (p27635 a b)) (p27637 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p550 a b)) (p27562 a b)) (p27592 a b)) (p27627 a b)) rfl
theorem p27640 : (c6882 a b) * TCGen.eval a b TCGen.b = (c6887 a b) := tc_inv a b (p27639 a b)
theorem p27641 : (c3574 a b) * TCGen.eval a b TCGen.b = (c6888 a b) := rfl
theorem p27642 : (c6888 a b) * TCGen.eval a b TCGen.B = (c3574 a b) := tc_inv a b (p27641 a b)
theorem p27643 : (c6888 a b) * TCGen.eval a b TCGen.a = (c6889 a b) := rfl
theorem p27645 : (c6889 a b) * TCGen.eval a b TCGen.B = (c6890 a b) := rfl
theorem p27647 : (c6890 a b) * TCGen.eval a b TCGen.a = (c6891 a b) := rfl
theorem p27649 : (c6891 a b) * TCGen.eval a b TCGen.b = (c6892 a b) := rfl
theorem p27650 : (c6892 a b) * TCGen.eval a b TCGen.B = (c6891 a b) := tc_inv a b (p27649 a b)
theorem p27651 : (c6892 a b) * TCGen.eval a b TCGen.a = (c6893 a b) := rfl
theorem p27652 : (c6893 a b) * TCGen.eval a b TCGen.A = (c6892 a b) := tc_inv a b (p27651 a b)
theorem p27653 : (c6893 a b) * TCGen.eval a b TCGen.B = (c6894 a b) := rfl
theorem p27654 : (c6894 a b) * TCGen.eval a b TCGen.b = (c6893 a b) := tc_inv a b (p27653 a b)
theorem p27655 : (c6894 a b) * TCGen.eval a b TCGen.a = (c6803 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p24949 a b)) (p24944 a b)) (p24973 a b)) (p11540 a b)) (p27641 a b)) (p27643 a b)) (p27645 a b)) (p27647 a b)) (p27649 a b)) (p27651 a b)) (p27653 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p550 a b)) (p23290 a b)) (p27570 a b)) rfl
theorem p27656 : (c6803 a b) * TCGen.eval a b TCGen.A = (c6894 a b) := tc_inv a b (p27655 a b)
theorem p27657 : (c6861 a b) * TCGen.eval a b TCGen.b = (c6895 a b) := rfl
theorem p27659 : (c6895 a b) * TCGen.eval a b TCGen.A = (c6896 a b) := rfl
theorem p27661 : (c6896 a b) * TCGen.eval a b TCGen.b = (c6897 a b) := rfl
theorem p27663 : (c6897 a b) * TCGen.eval a b TCGen.a = (c6898 a b) := rfl
theorem p27665 : (c6898 a b) * TCGen.eval a b TCGen.b = (c6899 a b) := rfl
theorem p27666 : (c6899 a b) * TCGen.eval a b TCGen.B = (c6898 a b) := tc_inv a b (p27665 a b)
theorem p27667 : (c6899 a b) * TCGen.eval a b TCGen.A = (c6900 a b) := rfl
theorem p27668 : (c6900 a b) * TCGen.eval a b TCGen.a = (c6899 a b) := tc_inv a b (p27667 a b)
theorem p27669 : (c6900 a b) * TCGen.eval a b TCGen.b = (c6901 a b) := rfl
theorem p27670 : (c6901 a b) * TCGen.eval a b TCGen.B = (c6900 a b) := tc_inv a b (p27669 a b)
theorem p27671 : (c6901 a b) * TCGen.eval a b TCGen.a = (c6902 a b) := rfl
theorem p27672 : (c6902 a b) * TCGen.eval a b TCGen.A = (c6901 a b) := tc_inv a b (p27671 a b)
theorem p27673 : (c6902 a b) * TCGen.eval a b TCGen.b = (c6314 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p24949 a b)) (p24933 a b)) (p27305 a b)) (p27544 a b)) (p27657 a b)) (p27659 a b)) (p27661 a b)) (p27663 a b)) (p27665 a b)) (p27667 a b)) (p27669 a b)) (p27671 a b)) (path_step a b (path_step a b (path_nil a b (c212 a b)) (p25023 a b)) (p25025 a b)) rfl
theorem p27674 : (c6314 a b) * TCGen.eval a b TCGen.B = (c6902 a b) := tc_inv a b (p27673 a b)
theorem p27675 : (c6768 a b) * TCGen.eval a b TCGen.a = (c6903 a b) := rfl
theorem p27676 : (c6903 a b) * TCGen.eval a b TCGen.A = (c6768 a b) := tc_inv a b (p27675 a b)
theorem p27677 : (c6903 a b) * TCGen.eval a b TCGen.b = (c6904 a b) := rfl
theorem p27678 : (c6904 a b) * TCGen.eval a b TCGen.B = (c6903 a b) := tc_inv a b (p27677 a b)
theorem p27679 : (c6904 a b) * TCGen.eval a b TCGen.A = (c6905 a b) := rfl
theorem p27680 : (c6905 a b) * TCGen.eval a b TCGen.a = (c6904 a b) := tc_inv a b (p27679 a b)
theorem p27681 : (c6905 a b) * TCGen.eval a b TCGen.B = (c6906 a b) := rfl
theorem p27682 : (c6906 a b) * TCGen.eval a b TCGen.b = (c6905 a b) := tc_inv a b (p27681 a b)
theorem p27683 : (c6906 a b) * TCGen.eval a b TCGen.a = (c6907 a b) := rfl
theorem p27684 : (c6907 a b) * TCGen.eval a b TCGen.A = (c6906 a b) := tc_inv a b (p27683 a b)
theorem p27685 : (c6907 a b) * TCGen.eval a b TCGen.b = (c6908 a b) := rfl
theorem p27686 : (c6908 a b) * TCGen.eval a b TCGen.B = (c6907 a b) := tc_inv a b (p27685 a b)
theorem p27687 : (c6908 a b) * TCGen.eval a b TCGen.A = (c6909 a b) := rfl
theorem p27688 : (c6909 a b) * TCGen.eval a b TCGen.a = (c6908 a b) := tc_inv a b (p27687 a b)
theorem p27689 : (c6909 a b) * TCGen.eval a b TCGen.B = (c6910 a b) := rfl
theorem p27690 : (c6910 a b) * TCGen.eval a b TCGen.b = (c6909 a b) := tc_inv a b (p27689 a b)
theorem p27691 : (c6910 a b) * TCGen.eval a b TCGen.a = (c5473 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p24949 a b)) (p24933 a b)) (p27295 a b)) (p27675 a b)) (p27677 a b)) (p27679 a b)) (p27681 a b)) (p27683 a b)) (p27685 a b)) (p27687 a b)) (p27689 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p550 a b)) (p552 a b)) (p21216 a b)) rfl
theorem p27692 : (c5473 a b) * TCGen.eval a b TCGen.A = (c6910 a b) := tc_inv a b (p27691 a b)
theorem p27693 : (c5732 a b) * TCGen.eval a b TCGen.B = (c6790 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p549 a b)) (p547 a b)) (p4101 a b)) (p4161 a b)) (p24944 a b)) (p24973 a b)) (p11541 a b)) (p22582 a b)) (p22945 a b)) (p22943 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c212 a b)) (p550 a b)) (p27562 a b)) (p27386 a b)) (p27351 a b)) (p27349 a b)) rfl
theorem p27694 : (c6790 a b) * TCGen.eval a b TCGen.b = (c5732 a b) := tc_inv a b (p27693 a b)
theorem p27695 : (c5733 a b) * TCGen.eval a b TCGen.a = (c6911 a b) := rfl
theorem p27696 : (c6911 a b) * TCGen.eval a b TCGen.A = (c5733 a b) := tc_inv a b (p27695 a b)
theorem p27698 : (c5473 a b) * TCGen.eval a b TCGen.a = (c6912 a b) := rfl
theorem p27700 : (c6912 a b) * TCGen.eval a b TCGen.B = (c3959 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p21216 a b)) (p27698 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p27562 a b)) (p27592 a b)) (p27594 a b)) (p13069 a b)) rfl
theorem p27701 : (c3959 a b) * TCGen.eval a b TCGen.b = (c6912 a b) := tc_inv a b (p27700 a b)
theorem p27702 : (c5474 a b) * TCGen.eval a b TCGen.a = (c6913 a b) := rfl
theorem p27704 : (c6913 a b) * TCGen.eval a b TCGen.a = (c6914 a b) := rfl
theorem p27705 : (c6914 a b) * TCGen.eval a b TCGen.A = (c6913 a b) := tc_inv a b (p27704 a b)
theorem p27706 : (c6914 a b) * TCGen.eval a b TCGen.b = (c6832 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p3335 a b)) (p21219 a b)) (p27702 a b)) (p27704 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p551 a b)) (p11884 a b)) (p4174 a b)) (p24964 a b)) (p24967 a b)) (p27466 a b)) rfl
theorem p27707 : (c6832 a b) * TCGen.eval a b TCGen.B = (c6914 a b) := tc_inv a b (p27706 a b)
theorem p27708 : (c1133 a b) * TCGen.eval a b TCGen.a = (c6887 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p3335 a b)) (p979 a b)) (p977 a b)) (p3061 a b)) (p3352 a b)) (p3354 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p27562 a b)) (p27592 a b)) (p27627 a b)) (p27640 a b)) rfl
theorem p27709 : (c6887 a b) * TCGen.eval a b TCGen.A = (c1133 a b) := tc_inv a b (p27708 a b)
theorem p27710 : (c5468 a b) * TCGen.eval a b TCGen.A = (c6915 a b) := rfl
theorem p27711 : (c6915 a b) * TCGen.eval a b TCGen.a = (c5468 a b) := tc_inv a b (p27710 a b)
theorem p27712 : (c5468 a b) * TCGen.eval a b TCGen.b = (c5473 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p554 a b)) (p556 a b)) (p557 a b)) (p21204 a b)) (p27710 a b)) (p27711 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p21216 a b)) (p27692 a b)) (p27691 a b)) rfl
theorem p27713 : (c5469 a b) = (c5473 a b) := tc_col a b rfl (p21206 a b) (p27712 a b)
theorem p27714 : (c5473 a b) = (c5469 a b) := tc_sym (p27713 a b)
theorem p27715 : (c5469 a b) = (c5473 a b) := tc_sym (p27714 a b)
theorem p27716 : (c5469 a b) * TCGen.eval a b TCGen.a = (c6912 a b) := tc_cong a b (p27715 a b) (p27698 a b) rfl
theorem p27717 : (c6912 a b) * TCGen.eval a b TCGen.A = (c5469 a b) := tc_inv a b (p27716 a b)
theorem p27718 : (c5469 a b) = (c5473 a b) := tc_sym (p27714 a b)
theorem p27719 : (c5469 a b) * TCGen.eval a b TCGen.A = (c6910 a b) := tc_cong a b (p27718 a b) (p27692 a b) rfl
theorem p27720 : (c6910 a b) * TCGen.eval a b TCGen.a = (c5469 a b) := tc_inv a b (p27719 a b)
theorem p27721 : (c5469 a b) = (c5473 a b) := tc_sym (p27714 a b)
theorem p27722 : (c5470 a b) = (c214 a b) := tc_col a b (p27721 a b) (p21208 a b) (p21217 a b)
theorem p27723 : (c214 a b) = (c5470 a b) := tc_sym (p27722 a b)
theorem p27724 : (c5470 a b) = (c214 a b) := tc_sym (p27723 a b)
theorem p27725 : (c214 a b) = (c5470 a b) := tc_sym (p27724 a b)
theorem p27726 : (c378 a b) = (c5471 a b) := tc_col a b (p27725 a b) (p3335 a b) (p21210 a b)
theorem p27727 : (c5471 a b) = (c378 a b) := tc_sym (p27726 a b)
theorem p27728 : (c214 a b) = (c5470 a b) := tc_sym (p27724 a b)
theorem p27729 : (c214 a b) * TCGen.eval a b TCGen.B = (c5469 a b) := tc_cong a b (p27728 a b) (p21209 a b) rfl
theorem p27730 : (c5469 a b) * TCGen.eval a b TCGen.b = (c214 a b) := tc_inv a b (p27729 a b)
theorem p27731 : (c378 a b) = (c5471 a b) := tc_sym (p27727 a b)
theorem p27732 : (c5474 a b) = (c5472 a b) := tc_col a b (p27731 a b) (p21219 a b) (p21212 a b)
theorem p27733 : (c5472 a b) = (c5474 a b) := tc_sym (p27732 a b)
theorem p27734 : (c5474 a b) = (c5472 a b) := tc_sym (p27733 a b)
theorem p27735 : (c5472 a b) = (c5474 a b) := tc_sym (p27734 a b)
theorem p27736 : (c5472 a b) * TCGen.eval a b TCGen.a = (c6913 a b) := tc_cong a b (p27735 a b) (p27702 a b) rfl
theorem p27737 : (c6913 a b) * TCGen.eval a b TCGen.A = (c5472 a b) := tc_inv a b (p27736 a b)
theorem p27738 : (c5472 a b) = (c5474 a b) := tc_sym (p27734 a b)
theorem p27739 : (c5472 a b) * TCGen.eval a b TCGen.A = (c6867 a b) := tc_cong a b (p27738 a b) (p27586 a b) rfl
theorem p27740 : (c6867 a b) * TCGen.eval a b TCGen.a = (c5472 a b) := tc_inv a b (p27739 a b)
theorem p27741 : (c5472 a b) = (c5474 a b) := tc_sym (p27734 a b)
theorem p27742 : (c5472 a b) * TCGen.eval a b TCGen.B = (c378 a b) := tc_cong a b (p27741 a b) (p21220 a b) rfl
theorem p27743 : (c378 a b) * TCGen.eval a b TCGen.b = (c5472 a b) := tc_inv a b (p27742 a b)
theorem p27744 : (c5468 a b) * TCGen.eval a b TCGen.a = (c6916 a b) := rfl
theorem p27745 : (c6916 a b) * TCGen.eval a b TCGen.A = (c5468 a b) := tc_inv a b (p27744 a b)
theorem p27746 : (c6916 a b) * TCGen.eval a b TCGen.b = (c5730 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p554 a b)) (p21204 a b)) (p27744 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p551 a b)) (p25023 a b)) (p27351 a b)) (p27572 a b)) (p22943 a b)) (p22941 a b)) (p22939 a b)) rfl
theorem p27748 : (c6916 a b) * TCGen.eval a b TCGen.B = (c6917 a b) := rfl
theorem p27749 : (c6917 a b) * TCGen.eval a b TCGen.b = (c6916 a b) := tc_inv a b (p27748 a b)
theorem p27750 : (c6917 a b) * TCGen.eval a b TCGen.B = (c5731 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p27729 a b)) (p21207 a b)) (p27744 a b)) (p27748 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p27562 a b)) (p27386 a b)) (p27351 a b)) (p27349 a b)) (p27694 a b)) (p22941 a b)) rfl
theorem p27752 : (c6803 a b) * TCGen.eval a b TCGen.a = (c6918 a b) := rfl
theorem p27754 : (c6918 a b) * TCGen.eval a b TCGen.a = (c6919 a b) := rfl
theorem p27755 : (c6919 a b) * TCGen.eval a b TCGen.A = (c6918 a b) := tc_inv a b (p27754 a b)
theorem p27756 : (c6919 a b) * TCGen.eval a b TCGen.a = (c6920 a b) := rfl
theorem p27758 : (c6920 a b) * TCGen.eval a b TCGen.B = (c6921 a b) := rfl
theorem p27760 : (c6921 a b) * TCGen.eval a b TCGen.a = (c6922 a b) := rfl
theorem p27762 : (c6922 a b) * TCGen.eval a b TCGen.a = (c6923 a b) := rfl
theorem p27764 : (c6923 a b) * TCGen.eval a b TCGen.a = (c6924 a b) := rfl
theorem p27765 : (c6924 a b) * TCGen.eval a b TCGen.A = (c6923 a b) := tc_inv a b (p27764 a b)
theorem p27766 : (c6924 a b) * TCGen.eval a b TCGen.B = (c6925 a b) := rfl
theorem p27767 : (c6925 a b) * TCGen.eval a b TCGen.b = (c6924 a b) := tc_inv a b (p27766 a b)
theorem p27768 : (c6925 a b) * TCGen.eval a b TCGen.a = (c6882 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p3335 a b)) (p980 a b)) (p27570 a b)) (p27752 a b)) (p27754 a b)) (p27756 a b)) (p27758 a b)) (p27760 a b)) (p27762 a b)) (p27764 a b)) (p27766 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p27562 a b)) (p27592 a b)) (p27627 a b)) rfl
theorem p27769 : (c6882 a b) * TCGen.eval a b TCGen.A = (c6925 a b) := tc_inv a b (p27768 a b)
theorem p27770 : (c6913 a b) * TCGen.eval a b TCGen.b = (c6926 a b) := rfl
theorem p27772 : (c6926 a b) * TCGen.eval a b TCGen.A = (c6927 a b) := rfl
theorem p27773 : (c6927 a b) * TCGen.eval a b TCGen.a = (c6926 a b) := tc_inv a b (p27772 a b)
theorem p27774 : (c6926 a b) * TCGen.eval a b TCGen.a = (c6928 a b) := rfl
theorem p27775 : (c6928 a b) * TCGen.eval a b TCGen.A = (c6926 a b) := tc_inv a b (p27774 a b)
theorem p27776 : (c6928 a b) * TCGen.eval a b TCGen.b = (c6929 a b) := rfl
theorem p27777 : (c6929 a b) * TCGen.eval a b TCGen.B = (c6928 a b) := tc_inv a b (p27776 a b)
theorem p27778 : (c6929 a b) * TCGen.eval a b TCGen.A = (c6930 a b) := rfl
theorem p27779 : (c6930 a b) * TCGen.eval a b TCGen.a = (c6929 a b) := tc_inv a b (p27778 a b)
theorem p27780 : (c6930 a b) * TCGen.eval a b TCGen.a = (c6910 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p3335 a b)) (p27743 a b)) (p27739 a b)) (p27740 a b)) (p27736 a b)) (p27770 a b)) (p27772 a b)) (p27773 a b)) (p27774 a b)) (p27776 a b)) (p27778 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p27729 a b)) (p27719 a b)) rfl
theorem p27781 : (c6929 a b) = (c6910 a b) := tc_col a b rfl (p27779 a b) (p27780 a b)
theorem p27782 : (c6910 a b) = (c6929 a b) := tc_sym (p27781 a b)
theorem p27783 : (c6929 a b) = (c6910 a b) := tc_sym (p27782 a b)
theorem p27784 : (c6910 a b) = (c6929 a b) := tc_sym (p27783 a b)
theorem p27785 : (c6910 a b) * TCGen.eval a b TCGen.A = (c6930 a b) := tc_cong a b (p27784 a b) (p27778 a b) rfl
theorem p27787 : (c6910 a b) = (c6929 a b) := tc_sym (p27783 a b)
theorem p27788 : (c6910 a b) * TCGen.eval a b TCGen.B = (c6928 a b) := tc_cong a b (p27787 a b) (p27777 a b) rfl
theorem p27790 : (c1142 a b) * TCGen.eval a b TCGen.a = (c6931 a b) := rfl
theorem p27791 : (c6931 a b) * TCGen.eval a b TCGen.A = (c1142 a b) := tc_inv a b (p27790 a b)
theorem p27792 : (c6931 a b) * TCGen.eval a b TCGen.b = (c6932 a b) := rfl
theorem p27794 : (c6932 a b) * TCGen.eval a b TCGen.b = (c6933 a b) := rfl
theorem p27795 : (c6933 a b) * TCGen.eval a b TCGen.B = (c6932 a b) := tc_inv a b (p27794 a b)
theorem p27796 : (c6933 a b) * TCGen.eval a b TCGen.a = (c6934 a b) := rfl
theorem p27797 : (c6934 a b) * TCGen.eval a b TCGen.A = (c6933 a b) := tc_inv a b (p27796 a b)
theorem p27798 : (c6934 a b) * TCGen.eval a b TCGen.a = (c6935 a b) := rfl
theorem p27799 : (c6935 a b) * TCGen.eval a b TCGen.A = (c6934 a b) := tc_inv a b (p27798 a b)
theorem p27800 : (c6935 a b) * TCGen.eval a b TCGen.b = (c6864 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p3335 a b)) (p27743 a b)) (p21214 a b)) (p3374 a b)) (p27790 a b)) (p27792 a b)) (p27794 a b)) (p27796 a b)) (p27798 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p551 a b)) (p25023 a b)) (p27351 a b)) (p27580 a b)) (p27578 a b)) rfl
theorem p27801 : (c6864 a b) * TCGen.eval a b TCGen.B = (c6935 a b) := tc_inv a b (p27800 a b)
theorem p27802 : (c6931 a b) * TCGen.eval a b TCGen.B = (c6936 a b) := rfl
theorem p27804 : (c6936 a b) * TCGen.eval a b TCGen.B = (c6937 a b) := rfl
theorem p27806 : (c6937 a b) * TCGen.eval a b TCGen.a = (c6938 a b) := rfl
theorem p27808 : (c6938 a b) * TCGen.eval a b TCGen.a = (c6939 a b) := rfl
theorem p27810 : (c6939 a b) * TCGen.eval a b TCGen.B = (c6940 a b) := rfl
theorem p27812 : (c6940 a b) * TCGen.eval a b TCGen.B = (c6865 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p3335 a b)) (p979 a b)) (p3372 a b)) (p3374 a b)) (p27790 a b)) (p27802 a b)) (p27804 a b)) (p27806 a b)) (p27808 a b)) (p27810 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p27562 a b)) (p27386 a b)) (p27351 a b)) (p27580 a b)) rfl
theorem p27813 : (c6865 a b) * TCGen.eval a b TCGen.b = (c6940 a b) := tc_inv a b (p27812 a b)
theorem p27814 : (c1097 a b) * TCGen.eval a b TCGen.b = (c6941 a b) := rfl
theorem p27815 : (c6941 a b) * TCGen.eval a b TCGen.B = (c1097 a b) := tc_inv a b (p27814 a b)
theorem p27816 : (c6941 a b) * TCGen.eval a b TCGen.a = (c6942 a b) := rfl
theorem p27818 : (c6942 a b) * TCGen.eval a b TCGen.B = (c6943 a b) := rfl
theorem p27819 : (c6943 a b) * TCGen.eval a b TCGen.b = (c6942 a b) := tc_inv a b (p27818 a b)
theorem p27820 : (c6943 a b) * TCGen.eval a b TCGen.a = (c6944 a b) := rfl
theorem p27821 : (c6944 a b) * TCGen.eval a b TCGen.A = (c6943 a b) := tc_inv a b (p27820 a b)
theorem p27822 : (c6944 a b) * TCGen.eval a b TCGen.b = (c6945 a b) := rfl
theorem p27823 : (c6945 a b) * TCGen.eval a b TCGen.B = (c6944 a b) := tc_inv a b (p27822 a b)
theorem p27824 : (c6945 a b) * TCGen.eval a b TCGen.a = (c6946 a b) := rfl
theorem p27825 : (c6946 a b) * TCGen.eval a b TCGen.A = (c6945 a b) := tc_inv a b (p27824 a b)
theorem p27826 : (c6946 a b) * TCGen.eval a b TCGen.B = (c6947 a b) := rfl
theorem p27827 : (c6947 a b) * TCGen.eval a b TCGen.b = (c6946 a b) := tc_inv a b (p27826 a b)
theorem p27828 : (c6947 a b) * TCGen.eval a b TCGen.a = (c6868 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p554 a b)) (p11964 a b)) (p11966 a b)) (p3240 a b)) (p27814 a b)) (p27816 a b)) (p27818 a b)) (p27820 a b)) (p27822 a b)) (p27824 a b)) (p27826 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p27562 a b)) (p27592 a b)) (p27590 a b)) rfl
theorem p27829 : (c6868 a b) * TCGen.eval a b TCGen.A = (c6947 a b) := tc_inv a b (p27828 a b)
theorem p27830 : (c5452 a b) * TCGen.eval a b TCGen.A = (c6948 a b) := rfl
theorem p27831 : (c6948 a b) * TCGen.eval a b TCGen.a = (c5452 a b) := tc_inv a b (p27830 a b)
theorem p27832 : (c6948 a b) * TCGen.eval a b TCGen.B = (c6949 a b) := rfl
theorem p27833 : (c6949 a b) * TCGen.eval a b TCGen.b = (c6948 a b) := tc_inv a b (p27832 a b)
theorem p27834 : (c6949 a b) * TCGen.eval a b TCGen.a = (c6950 a b) := rfl
theorem p27835 : (c6950 a b) * TCGen.eval a b TCGen.A = (c6949 a b) := tc_inv a b (p27834 a b)
theorem p27836 : (c6950 a b) * TCGen.eval a b TCGen.b = (c6951 a b) := rfl
theorem p27837 : (c6951 a b) * TCGen.eval a b TCGen.B = (c6950 a b) := tc_inv a b (p27836 a b)
theorem p27838 : (c6951 a b) * TCGen.eval a b TCGen.A = (c6952 a b) := rfl
theorem p27839 : (c6952 a b) * TCGen.eval a b TCGen.a = (c6951 a b) := tc_inv a b (p27838 a b)
theorem p27840 : (c6952 a b) * TCGen.eval a b TCGen.B = (c6953 a b) := rfl
theorem p27841 : (c6953 a b) * TCGen.eval a b TCGen.b = (c6952 a b) := tc_inv a b (p27840 a b)
theorem p27842 : (c6953 a b) * TCGen.eval a b TCGen.a = (c6954 a b) := rfl
theorem p27843 : (c6954 a b) * TCGen.eval a b TCGen.A = (c6953 a b) := tc_inv a b (p27842 a b)
theorem p27844 : (c6954 a b) * TCGen.eval a b TCGen.b = (c6870 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p554 a b)) (p556 a b)) (p21127 a b)) (p3299 a b)) (p21164 a b)) (p27830 a b)) (p27832 a b)) (p27834 a b)) (p27836 a b)) (p27838 a b)) (p27840 a b)) (p27842 a b)) (path_step a b (path_step a b (path_nil a b (c213 a b)) (p27562 a b)) (p27595 a b)) rfl
theorem p27845 : (c6870 a b) * TCGen.eval a b TCGen.B = (c6954 a b) := tc_inv a b (p27844 a b)
theorem p27846 : (c6912 a b) * TCGen.eval a b TCGen.b = (c6955 a b) := rfl
theorem p27847 : (c6955 a b) * TCGen.eval a b TCGen.B = (c6912 a b) := tc_inv a b (p27846 a b)
theorem p27848 : (c6955 a b) * TCGen.eval a b TCGen.b = (c3958 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p554 a b)) (p21204 a b)) (p21206 a b)) (p27716 a b)) (p27846 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p551 a b)) (p25023 a b)) (p27387 a b)) (p27592 a b)) (p27590 a b)) (p27588 a b)) (p13071 a b)) (p13069 a b)) (p13067 a b)) rfl
theorem p27850 : (c1096 a b) * TCGen.eval a b TCGen.B = (c6956 a b) := rfl
theorem p27851 : (c6956 a b) * TCGen.eval a b TCGen.b = (c1096 a b) := tc_inv a b (p27850 a b)
theorem p27852 : (c6956 a b) * TCGen.eval a b TCGen.B = (c6957 a b) := rfl
theorem p27853 : (c6957 a b) * TCGen.eval a b TCGen.b = (c6956 a b) := tc_inv a b (p27852 a b)
theorem p27854 : (c6957 a b) * TCGen.eval a b TCGen.a = (c6958 a b) := rfl
theorem p27856 : (c6958 a b) * TCGen.eval a b TCGen.B = (c6833 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p552 a b)) (p27729 a b)) (p21207 a b)) (p21205 a b)) (p11964 a b)) (p11966 a b)) (p27850 a b)) (p27852 a b)) (p27854 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c213 a b)) (p27562 a b)) (p27386 a b)) (p25024 a b)) (p11884 a b)) (p24747 a b)) (p27474 a b)) rfl
theorem p27858 : (c6912 a b) * TCGen.eval a b TCGen.a = (c6959 a b) := rfl
theorem p27859 : (c6959 a b) * TCGen.eval a b TCGen.A = (c6912 a b) := tc_inv a b (p27858 a b)
theorem p27860 : (c3960 a b) * TCGen.eval a b TCGen.a = (c6960 a b) := rfl
theorem p27861 : (c6960 a b) * TCGen.eval a b TCGen.A = (c3960 a b) := tc_inv a b (p27860 a b)
theorem p27863 : (c3385 a b) * TCGen.eval a b TCGen.b = (c6961 a b) := rfl
theorem p27864 : (c6961 a b) * TCGen.eval a b TCGen.B = (c3385 a b) := tc_inv a b (p27863 a b)
theorem p27866 : (c3053 a b) * TCGen.eval a b TCGen.a = (c6962 a b) := rfl
theorem p27867 : (c6962 a b) * TCGen.eval a b TCGen.A = (c3053 a b) := tc_inv a b (p27866 a b)
theorem p27868 : (c6962 a b) * TCGen.eval a b TCGen.a = (c6963 a b) := rfl
theorem p27869 : (c6963 a b) * TCGen.eval a b TCGen.A = (c6962 a b) := tc_inv a b (p27868 a b)
theorem p27870 : (c6963 a b) * TCGen.eval a b TCGen.b = (c6930 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p980 a b)) (p982 a b)) (p13810 a b)) (p8620 a b)) (p24858 a b)) (p27866 a b)) (p27868 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p27729 a b)) (p27719 a b)) (p27785 a b)) rfl
theorem p27871 : (c6930 a b) * TCGen.eval a b TCGen.B = (c6963 a b) := tc_inv a b (p27870 a b)
theorem p27872 : (c6919 a b) * TCGen.eval a b TCGen.B = (c6964 a b) := rfl
theorem p27873 : (c6964 a b) * TCGen.eval a b TCGen.b = (c6919 a b) := tc_inv a b (p27872 a b)
theorem p27874 : (c6964 a b) * TCGen.eval a b TCGen.a = (c2273 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p980 a b)) (p27570 a b)) (p27752 a b)) (p27754 a b)) (p27872 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p554 a b)) (p556 a b)) (p2750 a b)) (p21136 a b)) (p21647 a b)) rfl
theorem p27875 : (c2273 a b) * TCGen.eval a b TCGen.A = (c6964 a b) := tc_inv a b (p27874 a b)
theorem p27876 : (c1143 a b) * TCGen.eval a b TCGen.b = (c6965 a b) := rfl
theorem p27877 : (c6965 a b) * TCGen.eval a b TCGen.B = (c1143 a b) := tc_inv a b (p27876 a b)
theorem p27878 : (c6965 a b) * TCGen.eval a b TCGen.a = (c6966 a b) := rfl
theorem p27880 : (c6966 a b) * TCGen.eval a b TCGen.b = (c6967 a b) := rfl
theorem p27881 : (c6967 a b) * TCGen.eval a b TCGen.B = (c6966 a b) := tc_inv a b (p27880 a b)
theorem p27882 : (c6967 a b) * TCGen.eval a b TCGen.b = (c6915 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p27743 a b)) (p21214 a b)) (p3374 a b)) (p3376 a b)) (p27876 a b)) (p27878 a b)) (p27880 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p27729 a b)) (p21207 a b)) (p27710 a b)) rfl
theorem p27883 : (c6915 a b) * TCGen.eval a b TCGen.B = (c6967 a b) := tc_inv a b (p27882 a b)
theorem p27884 : (c1142 a b) * TCGen.eval a b TCGen.B = (c6968 a b) := rfl
theorem p27885 : (c6968 a b) * TCGen.eval a b TCGen.b = (c1142 a b) := tc_inv a b (p27884 a b)
theorem p27886 : (c6968 a b) * TCGen.eval a b TCGen.B = (c6969 a b) := rfl
theorem p27887 : (c6969 a b) * TCGen.eval a b TCGen.b = (c6968 a b) := tc_inv a b (p27886 a b)
theorem p27888 : (c6969 a b) * TCGen.eval a b TCGen.a = (c6970 a b) := rfl
theorem p27889 : (c6970 a b) * TCGen.eval a b TCGen.A = (c6969 a b) := tc_inv a b (p27888 a b)
theorem p27890 : (c6970 a b) * TCGen.eval a b TCGen.B = (c6971 a b) := rfl
theorem p27891 : (c6971 a b) * TCGen.eval a b TCGen.b = (c6970 a b) := tc_inv a b (p27890 a b)
theorem p27892 : (c6971 a b) * TCGen.eval a b TCGen.B = (c6915 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p979 a b)) (p3372 a b)) (p3374 a b)) (p27884 a b)) (p27886 a b)) (p27888 a b)) (p27890 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p554 a b)) (p21204 a b)) (p27710 a b)) rfl
theorem p27893 : (c6915 a b) * TCGen.eval a b TCGen.b = (c6971 a b) := tc_inv a b (p27892 a b)
theorem p27894 : (c6870 a b) * TCGen.eval a b TCGen.a = (c6972 a b) := rfl
theorem p27896 : (c6972 a b) * TCGen.eval a b TCGen.a = (c6973 a b) := rfl
theorem p27898 : (c6973 a b) * TCGen.eval a b TCGen.b = (c6974 a b) := rfl
theorem p27900 : (c6974 a b) * TCGen.eval a b TCGen.a = (c6975 a b) := rfl
theorem p27902 : (c6975 a b) * TCGen.eval a b TCGen.a = (c6976 a b) := rfl
theorem p27904 : (c6976 a b) * TCGen.eval a b TCGen.a = (c6977 a b) := rfl
theorem p27905 : (c6977 a b) * TCGen.eval a b TCGen.A = (c6976 a b) := tc_inv a b (p27904 a b)
theorem p27906 : (c6977 a b) * TCGen.eval a b TCGen.b = (c6978 a b) := rfl
theorem p27907 : (c6978 a b) * TCGen.eval a b TCGen.B = (c6977 a b) := tc_inv a b (p27906 a b)
theorem p27908 : (c6978 a b) * TCGen.eval a b TCGen.a = (c6930 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p980 a b)) (p23289 a b)) (p27562 a b)) (p27595 a b)) (p27894 a b)) (p27896 a b)) (p27898 a b)) (p27900 a b)) (p27902 a b)) (p27904 a b)) (p27906 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p27729 a b)) (p27719 a b)) (p27785 a b)) rfl
theorem p27909 : (c6930 a b) * TCGen.eval a b TCGen.A = (c6978 a b) := tc_inv a b (p27908 a b)
theorem p27910 : (c3313 a b) * TCGen.eval a b TCGen.A = (c6979 a b) := rfl
theorem p27911 : (c6979 a b) * TCGen.eval a b TCGen.a = (c3313 a b) := tc_inv a b (p27910 a b)
theorem p27913 : (c6802 a b) * TCGen.eval a b TCGen.a = (c6980 a b) := rfl
theorem p27915 : (c6980 a b) * TCGen.eval a b TCGen.a = (c6981 a b) := rfl
theorem p27916 : (c6981 a b) * TCGen.eval a b TCGen.A = (c6980 a b) := tc_inv a b (p27915 a b)
theorem p27917 : (c6981 a b) * TCGen.eval a b TCGen.b = (c6982 a b) := rfl
theorem p27918 : (c6982 a b) * TCGen.eval a b TCGen.B = (c6981 a b) := tc_inv a b (p27917 a b)
theorem p27919 : (c6982 a b) * TCGen.eval a b TCGen.b = (c6983 a b) := rfl
theorem p27921 : (c6983 a b) * TCGen.eval a b TCGen.a = (c6984 a b) := rfl
theorem p27922 : (c6984 a b) * TCGen.eval a b TCGen.A = (c6983 a b) := tc_inv a b (p27921 a b)
theorem p27923 : (c6984 a b) * TCGen.eval a b TCGen.a = (c6985 a b) := rfl
theorem p27924 : (c6985 a b) * TCGen.eval a b TCGen.A = (c6984 a b) := tc_inv a b (p27923 a b)
theorem p27925 : (c6985 a b) * TCGen.eval a b TCGen.b = (c6986 a b) := rfl
theorem p27926 : (c6986 a b) * TCGen.eval a b TCGen.B = (c6985 a b) := tc_inv a b (p27925 a b)
theorem p27927 : (c6986 a b) * TCGen.eval a b TCGen.b = (c6987 a b) := rfl
theorem p27928 : (c6987 a b) * TCGen.eval a b TCGen.B = (c6986 a b) := tc_inv a b (p27927 a b)
theorem p27929 : (c6987 a b) * TCGen.eval a b TCGen.a = (c6915 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p980 a b)) (p982 a b)) (p27376 a b)) (p27913 a b)) (p27915 a b)) (p27917 a b)) (p27919 a b)) (p27921 a b)) (p27923 a b)) (p27925 a b)) (p27927 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p27729 a b)) (p21207 a b)) (p27710 a b)) rfl
theorem p27930 : (c6915 a b) * TCGen.eval a b TCGen.A = (c6987 a b) := tc_inv a b (p27929 a b)
theorem p27931 : (c6918 a b) * TCGen.eval a b TCGen.B = (c6988 a b) := rfl
theorem p27932 : (c6988 a b) * TCGen.eval a b TCGen.b = (c6918 a b) := tc_inv a b (p27931 a b)
theorem p27933 : (c6988 a b) * TCGen.eval a b TCGen.A = (c6989 a b) := rfl
theorem p27934 : (c6989 a b) * TCGen.eval a b TCGen.a = (c6988 a b) := tc_inv a b (p27933 a b)
theorem p27935 : (c6988 a b) * TCGen.eval a b TCGen.a = (c6990 a b) := rfl
theorem p27936 : (c6990 a b) * TCGen.eval a b TCGen.A = (c6988 a b) := tc_inv a b (p27935 a b)
theorem p27937 : (c6990 a b) * TCGen.eval a b TCGen.B = (c6867 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p980 a b)) (p27570 a b)) (p27656 a b)) (p27655 a b)) (p27752 a b)) (p27931 a b)) (p27933 a b)) (p27934 a b)) (p27935 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p27743 a b)) (p27739 a b)) (p27584 a b)) (p27583 a b)) rfl
theorem p27938 : (c6867 a b) * TCGen.eval a b TCGen.b = (c6990 a b) := tc_inv a b (p27937 a b)
theorem p27939 : (c6981 a b) * TCGen.eval a b TCGen.B = (c6991 a b) := rfl
theorem p27941 : (c6991 a b) * TCGen.eval a b TCGen.B = (c6992 a b) := rfl
theorem p27943 : (c6992 a b) * TCGen.eval a b TCGen.a = (c6993 a b) := rfl
theorem p27944 : (c6993 a b) * TCGen.eval a b TCGen.A = (c6992 a b) := tc_inv a b (p27943 a b)
theorem p27945 : (c6993 a b) * TCGen.eval a b TCGen.a = (c6994 a b) := rfl
theorem p27946 : (c6994 a b) * TCGen.eval a b TCGen.A = (c6993 a b) := tc_inv a b (p27945 a b)
theorem p27947 : (c6994 a b) * TCGen.eval a b TCGen.B = (c6995 a b) := rfl
theorem p27948 : (c6995 a b) * TCGen.eval a b TCGen.b = (c6994 a b) := tc_inv a b (p27947 a b)
theorem p27949 : (c6995 a b) * TCGen.eval a b TCGen.B = (c6987 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p980 a b)) (p27570 a b)) (p27379 a b)) (p27913 a b)) (p27915 a b)) (p27939 a b)) (p27941 a b)) (p27943 a b)) (p27945 a b)) (p27947 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p554 a b)) (p21204 a b)) (p27710 a b)) (p27930 a b)) rfl
theorem p27950 : (c6987 a b) * TCGen.eval a b TCGen.b = (c6995 a b) := tc_inv a b (p27949 a b)
theorem p27951 : (c6913 a b) * TCGen.eval a b TCGen.B = (c6996 a b) := rfl
theorem p27952 : (c6996 a b) * TCGen.eval a b TCGen.b = (c6913 a b) := tc_inv a b (p27951 a b)
theorem p27953 : (c6996 a b) * TCGen.eval a b TCGen.a = (c6997 a b) := rfl
theorem p27954 : (c6997 a b) * TCGen.eval a b TCGen.A = (c6996 a b) := tc_inv a b (p27953 a b)
theorem p27955 : (c6997 a b) * TCGen.eval a b TCGen.b = (c6998 a b) := rfl
theorem p27956 : (c6998 a b) * TCGen.eval a b TCGen.B = (c6997 a b) := tc_inv a b (p27955 a b)
theorem p27957 : (c6998 a b) * TCGen.eval a b TCGen.a = (c6999 a b) := rfl
theorem p27958 : (c6999 a b) * TCGen.eval a b TCGen.A = (c6998 a b) := tc_inv a b (p27957 a b)
theorem p27959 : (c6999 a b) * TCGen.eval a b TCGen.B = (c7000 a b) := rfl
theorem p27960 : (c7000 a b) * TCGen.eval a b TCGen.b = (c6999 a b) := tc_inv a b (p27959 a b)
theorem p27961 : (c7000 a b) * TCGen.eval a b TCGen.a = (c7001 a b) := rfl
theorem p27962 : (c7001 a b) * TCGen.eval a b TCGen.A = (c7000 a b) := tc_inv a b (p27961 a b)
theorem p27963 : (c7001 a b) * TCGen.eval a b TCGen.b = (c6230 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p27743 a b)) (p27736 a b)) (p27951 a b)) (p27953 a b)) (p27955 a b)) (p27957 a b)) (p27959 a b)) (p27961 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p554 a b)) (p556 a b)) (p21127 a b)) (p21142 a b)) (p21147 a b)) (p24713 a b)) rfl
theorem p27964 : (c6230 a b) * TCGen.eval a b TCGen.B = (c7001 a b) := tc_inv a b (p27963 a b)
theorem p27965 : (c6990 a b) * TCGen.eval a b TCGen.a = (c7002 a b) := rfl
theorem p27967 : (c7002 a b) * TCGen.eval a b TCGen.b = (c7003 a b) := rfl
theorem p27969 : (c7003 a b) * TCGen.eval a b TCGen.A = (c7004 a b) := rfl
theorem p27970 : (c7004 a b) * TCGen.eval a b TCGen.a = (c7003 a b) := tc_inv a b (p27969 a b)
theorem p27971 : (c7004 a b) * TCGen.eval a b TCGen.b = (c7005 a b) := rfl
theorem p27972 : (c7005 a b) * TCGen.eval a b TCGen.B = (c7004 a b) := tc_inv a b (p27971 a b)
theorem p27973 : (c7005 a b) * TCGen.eval a b TCGen.a = (c7006 a b) := rfl
theorem p27974 : (c7006 a b) * TCGen.eval a b TCGen.A = (c7005 a b) := tc_inv a b (p27973 a b)
theorem p27975 : (c7006 a b) * TCGen.eval a b TCGen.b = (c7007 a b) := rfl
theorem p27976 : (c7007 a b) * TCGen.eval a b TCGen.B = (c7006 a b) := tc_inv a b (p27975 a b)
theorem p27977 : (c7007 a b) * TCGen.eval a b TCGen.A = (c7008 a b) := rfl
theorem p27978 : (c7008 a b) * TCGen.eval a b TCGen.a = (c7007 a b) := tc_inv a b (p27977 a b)
theorem p27979 : (c7008 a b) * TCGen.eval a b TCGen.b = (c7009 a b) := rfl
theorem p27980 : (c7009 a b) * TCGen.eval a b TCGen.B = (c7008 a b) := tc_inv a b (p27979 a b)
theorem p27981 : (c7009 a b) * TCGen.eval a b TCGen.a = (c3959 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p27743 a b)) (p27739 a b)) (p27938 a b)) (p27965 a b)) (p27967 a b)) (p27969 a b)) (p27971 a b)) (p27973 a b)) (p27975 a b)) (p27977 a b)) (p27979 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p27729 a b)) (p27716 a b)) (p27700 a b)) rfl
theorem p27982 : (c3959 a b) * TCGen.eval a b TCGen.A = (c7009 a b) := tc_inv a b (p27981 a b)
theorem p27983 : (c6867 a b) * TCGen.eval a b TCGen.B = (c7010 a b) := rfl
theorem p27985 : (c7010 a b) * TCGen.eval a b TCGen.a = (c7011 a b) := rfl
theorem p27987 : (c7011 a b) * TCGen.eval a b TCGen.b = (c7012 a b) := rfl
theorem p27989 : (c7012 a b) * TCGen.eval a b TCGen.A = (c7013 a b) := rfl
theorem p27990 : (c7013 a b) * TCGen.eval a b TCGen.a = (c7012 a b) := tc_inv a b (p27989 a b)
theorem p27991 : (c7013 a b) * TCGen.eval a b TCGen.B = (c4465 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p27743 a b)) (p27739 a b)) (p27983 a b)) (p27985 a b)) (p27987 a b)) (p27989 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p554 a b)) (p11964 a b)) (p11966 a b)) (p20581 a b)) (p20600 a b)) (p20604 a b)) (p15241 a b)) (p15239 a b)) rfl
theorem p27992 : (c4465 a b) * TCGen.eval a b TCGen.b = (c7013 a b) := tc_inv a b (p27991 a b)
theorem p27993 : (c6996 a b) * TCGen.eval a b TCGen.B = (c7014 a b) := rfl
theorem p27995 : (c7014 a b) * TCGen.eval a b TCGen.B = (c7015 a b) := rfl
theorem p27996 : (c7015 a b) * TCGen.eval a b TCGen.b = (c7014 a b) := tc_inv a b (p27995 a b)
theorem p27997 : (c7015 a b) * TCGen.eval a b TCGen.a = (c7016 a b) := rfl
theorem p27998 : (c7016 a b) * TCGen.eval a b TCGen.A = (c7015 a b) := tc_inv a b (p27997 a b)
theorem p27999 : (c7016 a b) * TCGen.eval a b TCGen.B = (c7017 a b) := rfl
theorem p28000 : (c7017 a b) * TCGen.eval a b TCGen.b = (c7016 a b) := tc_inv a b (p27999 a b)
theorem p28001 : (c7017 a b) * TCGen.eval a b TCGen.B = (c6909 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p3335 a b)) (p979 a b)) (p3372 a b)) (p21215 a b)) (p27736 a b)) (p27951 a b)) (p27993 a b)) (p27995 a b)) (p27997 a b)) (p27999 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c214 a b)) (p554 a b)) (p21204 a b)) (p21206 a b)) (p27719 a b)) (p27690 a b)) rfl
theorem p28002 : (c6909 a b) * TCGen.eval a b TCGen.b = (c7017 a b) := tc_inv a b (p28001 a b)
theorem p28003 : (c6928 a b) * TCGen.eval a b TCGen.a = (c7018 a b) := rfl
theorem p28004 : (c7018 a b) * TCGen.eval a b TCGen.A = (c6928 a b) := tc_inv a b (p28003 a b)
theorem p28006 : (c6928 a b) * TCGen.eval a b TCGen.B = (c7019 a b) := rfl
theorem p28012 : (c1097 a b) * TCGen.eval a b TCGen.B = (c7021 a b) := rfl
theorem p28013 : (c7021 a b) * TCGen.eval a b TCGen.b = (c1097 a b) := tc_inv a b (p28012 a b)
theorem p28014 : (c7021 a b) * TCGen.eval a b TCGen.a = (c6971 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p11966 a b)) (p3240 a b)) (p28012 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p21204 a b)) (p27710 a b)) (p27893 a b)) rfl
theorem p28015 : (c6971 a b) * TCGen.eval a b TCGen.A = (c7021 a b) := tc_inv a b (p28014 a b)
theorem p28016 : (c2396 a b) * TCGen.eval a b TCGen.b = (c379 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p2748 a b)) (p21136 a b)) (p21629 a b)) (p4511 a b)) (p4513 a b)) (p7516 a b)) (p7679 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p555 a b)) (p553 a b)) (p23290 a b)) rfl
theorem p28017 : (c2396 a b) = (c6803 a b) := tc_col_i a b (p28016 a b) (p27570 a b) rfl
theorem p28018 : (c6803 a b) = (c2396 a b) := tc_sym (p28017 a b)
theorem p28019 : (c2396 a b) = (c6803 a b) := tc_sym (p28018 a b)
theorem p28020 : (c2396 a b) * TCGen.eval a b TCGen.a = (c6918 a b) := tc_cong a b (p28019 a b) (p27752 a b) rfl
theorem p28021 : (c6918 a b) * TCGen.eval a b TCGen.A = (c2396 a b) := tc_inv a b (p28020 a b)
theorem p28022 : (c2396 a b) = (c6803 a b) := tc_sym (p28018 a b)
theorem p28023 : (c2335 a b) = (c6894 a b) := tc_col a b (p28022 a b) (p7678 a b) (p27656 a b)
theorem p28024 : (c6894 a b) = (c2335 a b) := tc_sym (p28023 a b)
theorem p28025 : (c2396 a b) = (c6803 a b) := tc_sym (p28018 a b)
theorem p28026 : (c2396 a b) * TCGen.eval a b TCGen.b = (c379 a b) := tc_cong a b (p28025 a b) (p27569 a b) rfl
theorem p28027 : (c379 a b) * TCGen.eval a b TCGen.B = (c2396 a b) := tc_inv a b (p28026 a b)
theorem p28028 : (c2396 a b) = (c6803 a b) := tc_sym (p28018 a b)
theorem p28029 : (c2395 a b) = (c6802 a b) := tc_col a b (p28028 a b) (p7677 a b) (p27379 a b)
theorem p28030 : (c6802 a b) = (c2395 a b) := tc_sym (p28029 a b)
theorem p28031 : (c2335 a b) = (c6894 a b) := tc_sym (p28024 a b)
theorem p28032 : (c2319 a b) = (c6893 a b) := tc_col a b (p28031 a b) (p7531 a b) (p27654 a b)
theorem p28033 : (c6893 a b) = (c2319 a b) := tc_sym (p28032 a b)
theorem p28034 : (c2395 a b) = (c6802 a b) := tc_sym (p28030 a b)
theorem p28035 : (c2395 a b) * TCGen.eval a b TCGen.a = (c6980 a b) := tc_cong a b (p28034 a b) (p27913 a b) rfl
theorem p28036 : (c6980 a b) * TCGen.eval a b TCGen.A = (c2395 a b) := tc_inv a b (p28035 a b)
theorem p28037 : (c2395 a b) = (c6802 a b) := tc_sym (p28030 a b)
theorem p28038 : (c2395 a b) * TCGen.eval a b TCGen.B = (c380 a b) := tc_cong a b (p28037 a b) (p27377 a b) rfl
theorem p28039 : (c380 a b) * TCGen.eval a b TCGen.b = (c2395 a b) := tc_inv a b (p28038 a b)
theorem p28040 : (c2319 a b) = (c6893 a b) := tc_sym (p28033 a b)
theorem p28041 : (c2337 a b) = (c6892 a b) := tc_col a b (p28040 a b) (p7527 a b) (p27652 a b)
theorem p28042 : (c6892 a b) = (c2337 a b) := tc_sym (p28041 a b)
theorem p28043 : (c2337 a b) = (c6892 a b) := tc_sym (p28042 a b)
theorem p28044 : (c2337 a b) * TCGen.eval a b TCGen.B = (c6891 a b) := tc_cong a b (p28043 a b) (p27650 a b) rfl
theorem p28045 : (c6891 a b) * TCGen.eval a b TCGen.b = (c2337 a b) := tc_inv a b (p28044 a b)
theorem p28046 : (c6220 a b) * TCGen.eval a b TCGen.B = (c6987 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p2748 a b)) (p2746 a b)) (p2665 a b)) (p11931 a b)) (p2999 a b)) (p3001 a b)) (p24688 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p21204 a b)) (p27710 a b)) (p27930 a b)) rfl
theorem p28047 : (c6220 a b) = (c6995 a b) := tc_col_i a b (p28046 a b) (p27950 a b) rfl
theorem p28048 : (c6995 a b) = (c6220 a b) := tc_sym (p28047 a b)
theorem p28049 : (c6220 a b) = (c6995 a b) := tc_sym (p28048 a b)
theorem p28050 : (c6221 a b) = (c6994 a b) := tc_col a b (p28049 a b) (p24690 a b) (p27948 a b)
theorem p28051 : (c6994 a b) = (c6221 a b) := tc_sym (p28050 a b)
theorem p28052 : (c6220 a b) = (c6995 a b) := tc_sym (p28048 a b)
theorem p28053 : (c6220 a b) * TCGen.eval a b TCGen.B = (c6987 a b) := tc_cong a b (p28052 a b) (p27949 a b) rfl
theorem p28055 : (c6221 a b) = (c6994 a b) := tc_sym (p28051 a b)
theorem p28056 : (c6222 a b) = (c6993 a b) := tc_col a b (p28055 a b) (p24692 a b) (p27946 a b)
theorem p28057 : (c6993 a b) = (c6222 a b) := tc_sym (p28056 a b)
theorem p28058 : (c6222 a b) = (c6993 a b) := tc_sym (p28057 a b)
theorem p28059 : (c6222 a b) * TCGen.eval a b TCGen.A = (c6992 a b) := tc_cong a b (p28058 a b) (p27944 a b) rfl
theorem p28060 : (c6992 a b) * TCGen.eval a b TCGen.a = (c6222 a b) := tc_inv a b (p28059 a b)
theorem p28061 : (c6961 a b) * TCGen.eval a b TCGen.A = (c7022 a b) := rfl
theorem p28062 : (c7022 a b) * TCGen.eval a b TCGen.a = (c6961 a b) := tc_inv a b (p28061 a b)
theorem p28063 : (c7022 a b) * TCGen.eval a b TCGen.a = (c6956 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p10934 a b)) (p27613 a b)) (p27612 a b)) (p27863 a b)) (p28061 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p11966 a b)) (p20581 a b)) (p20580 a b)) (p27850 a b)) rfl
theorem p28064 : (c6961 a b) = (c6956 a b) := tc_col a b rfl (p28062 a b) (p28063 a b)
theorem p28065 : (c6956 a b) = (c6961 a b) := tc_sym (p28064 a b)
theorem p28066 : (c6961 a b) = (c6956 a b) := tc_sym (p28065 a b)
theorem p28067 : (c6956 a b) = (c6961 a b) := tc_sym (p28066 a b)
theorem p28068 : (c6956 a b) * TCGen.eval a b TCGen.A = (c7022 a b) := tc_cong a b (p28067 a b) (p28061 a b) rfl
theorem p28070 : (c6956 a b) = (c6961 a b) := tc_sym (p28066 a b)
theorem p28071 : (c6957 a b) = (c3385 a b) := tc_col a b (p28070 a b) (p27852 a b) (p27864 a b)
theorem p28072 : (c3385 a b) = (c6957 a b) := tc_sym (p28071 a b)
theorem p28073 : (c6957 a b) = (c3385 a b) := tc_sym (p28072 a b)
theorem p28074 : (c3385 a b) = (c6957 a b) := tc_sym (p28073 a b)
theorem p28075 : (c3386 a b) = (c6958 a b) := tc_col a b (p28074 a b) (p10936 a b) (p27854 a b)
theorem p28076 : (c6958 a b) = (c3386 a b) := tc_sym (p28075 a b)
theorem p28077 : (c3385 a b) = (c6957 a b) := tc_sym (p28073 a b)
theorem p28078 : (c3385 a b) * TCGen.eval a b TCGen.b = (c6956 a b) := tc_cong a b (p28077 a b) (p27853 a b) rfl
theorem p28079 : (c6956 a b) * TCGen.eval a b TCGen.B = (c3385 a b) := tc_inv a b (p28078 a b)
theorem p28080 : (c3386 a b) = (c6958 a b) := tc_sym (p28076 a b)
theorem p28081 : (c6839 a b) = (c6833 a b) := tc_col a b (p28080 a b) (p27490 a b) (p27856 a b)
theorem p28082 : (c6833 a b) = (c6839 a b) := tc_sym (p28081 a b)
theorem p28083 : (c6839 a b) = (c6833 a b) := tc_sym (p28082 a b)
theorem p28084 : (c6833 a b) = (c6839 a b) := tc_sym (p28083 a b)
theorem p28085 : (c6834 a b) = (c6840 a b) := tc_col a b (p28084 a b) (p27476 a b) (p27492 a b)
theorem p28086 : (c6840 a b) = (c6834 a b) := tc_sym (p28085 a b)
theorem p28087 : (c6833 a b) = (c6839 a b) := tc_sym (p28083 a b)
theorem p28088 : (c6833 a b) * TCGen.eval a b TCGen.b = (c3386 a b) := tc_cong a b (p28087 a b) (p27491 a b) rfl
theorem p28089 : (c3386 a b) * TCGen.eval a b TCGen.B = (c6833 a b) := tc_inv a b (p28088 a b)
theorem p28090 : (c6834 a b) = (c6840 a b) := tc_sym (p28086 a b)
theorem p28091 : (c6835 a b) = (c6841 a b) := tc_col a b (p28090 a b) (p27478 a b) (p27494 a b)
theorem p28092 : (c6841 a b) = (c6835 a b) := tc_sym (p28091 a b)
theorem p28093 : (c6835 a b) = (c6841 a b) := tc_sym (p28092 a b)
theorem p28094 : (c6835 a b) * TCGen.eval a b TCGen.B = (c6842 a b) := tc_cong a b (p28093 a b) (p27496 a b) rfl
theorem p28095 : (c6842 a b) * TCGen.eval a b TCGen.b = (c6835 a b) := tc_inv a b (p28094 a b)
theorem p28096 : (c6956 a b) * TCGen.eval a b TCGen.a = (c7023 a b) := rfl
theorem p28097 : (c7023 a b) * TCGen.eval a b TCGen.A = (c6956 a b) := tc_inv a b (p28096 a b)
theorem p28098 : (c7023 a b) * TCGen.eval a b TCGen.b = (c7024 a b) := rfl
theorem p28100 : (c7024 a b) * TCGen.eval a b TCGen.b = (c7025 a b) := rfl
theorem p28101 : (c7025 a b) * TCGen.eval a b TCGen.B = (c7024 a b) := tc_inv a b (p28100 a b)
theorem p28102 : (c7025 a b) * TCGen.eval a b TCGen.a = (c7019 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p10934 a b)) (p28078 a b)) (p28096 a b)) (p28098 a b)) (p28100 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p555 a b)) (p27729 a b)) (p27719 a b)) (p27788 a b)) (p28006 a b)) rfl
theorem p28103 : (c7019 a b) * TCGen.eval a b TCGen.A = (c7025 a b) := tc_inv a b (p28102 a b)
theorem p28104 : (c7023 a b) * TCGen.eval a b TCGen.B = (c7026 a b) := rfl
theorem p28106 : (c7026 a b) * TCGen.eval a b TCGen.B = (c7027 a b) := rfl
theorem p28108 : (c7027 a b) * TCGen.eval a b TCGen.a = (c7017 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p11966 a b)) (p27850 a b)) (p28096 a b)) (p28104 a b)) (p28106 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p21204 a b)) (p21206 a b)) (p27719 a b)) (p27690 a b)) (p28002 a b)) rfl
theorem p28109 : (c7017 a b) * TCGen.eval a b TCGen.A = (c7027 a b) := tc_inv a b (p28108 a b)
theorem p28110 : (c1115 a b) * TCGen.eval a b TCGen.a = (c7028 a b) := rfl
theorem p28111 : (c7028 a b) * TCGen.eval a b TCGen.A = (c1115 a b) := tc_inv a b (p28110 a b)
theorem p28112 : (c7028 a b) * TCGen.eval a b TCGen.B = (c7029 a b) := rfl
theorem p28114 : (c7029 a b) * TCGen.eval a b TCGen.a = (c7030 a b) := rfl
theorem p28116 : (c7030 a b) * TCGen.eval a b TCGen.a = (c7031 a b) := rfl
theorem p28117 : (c7031 a b) * TCGen.eval a b TCGen.A = (c7030 a b) := tc_inv a b (p28116 a b)
theorem p28118 : (c7031 a b) * TCGen.eval a b TCGen.a = (c7032 a b) := rfl
theorem p28119 : (c7032 a b) * TCGen.eval a b TCGen.A = (c7031 a b) := tc_inv a b (p28118 a b)
theorem p28120 : (c7032 a b) * TCGen.eval a b TCGen.B = (c7033 a b) := rfl
theorem p28121 : (c7033 a b) * TCGen.eval a b TCGen.b = (c7032 a b) := tc_inv a b (p28120 a b)
theorem p28122 : (c7033 a b) * TCGen.eval a b TCGen.a = (c6987 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p2748 a b)) (p2749 a b)) (p21127 a b)) (p3299 a b)) (p3301 a b)) (p28110 a b)) (p28112 a b)) (p28114 a b)) (p28116 a b)) (p28118 a b)) (p28120 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p21204 a b)) (p27710 a b)) (p27930 a b)) rfl
theorem p28123 : (c6987 a b) * TCGen.eval a b TCGen.A = (c7033 a b) := tc_inv a b (p28122 a b)
theorem p28124 : (c2339 a b) * TCGen.eval a b TCGen.b = (c5355 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p2748 a b)) (p21136 a b)) (p21647 a b)) (p21646 a b)) (p21629 a b)) (p7532 a b)) (p21656 a b)) (p21655 a b)) (p7534 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p11966 a b)) (p20581 a b)) (p20579 a b)) (p20578 a b)) rfl
theorem p28125 : (c5355 a b) * TCGen.eval a b TCGen.B = (c2339 a b) := tc_inv a b (p28124 a b)
theorem p28126 : (c993 a b) * TCGen.eval a b TCGen.a = (c7034 a b) := rfl
theorem p28127 : (c7034 a b) * TCGen.eval a b TCGen.A = (c993 a b) := tc_inv a b (p28126 a b)
theorem p28128 : (c7034 a b) * TCGen.eval a b TCGen.b = (c7035 a b) := rfl
theorem p28130 : (c7035 a b) * TCGen.eval a b TCGen.b = (c7036 a b) := rfl
theorem p28132 : (c7036 a b) * TCGen.eval a b TCGen.a = (c7037 a b) := rfl
theorem p28134 : (c7037 a b) * TCGen.eval a b TCGen.a = (c7038 a b) := rfl
theorem p28136 : (c7038 a b) * TCGen.eval a b TCGen.b = (c6963 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p2748 a b)) (p21136 a b)) (p3032 a b)) (p2973 a b)) (p28126 a b)) (p28128 a b)) (p28130 a b)) (p28132 a b)) (p28134 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p555 a b)) (p27729 a b)) (p27719 a b)) (p27785 a b)) (p27871 a b)) rfl
theorem p28137 : (c6963 a b) * TCGen.eval a b TCGen.B = (c7038 a b) := tc_inv a b (p28136 a b)
theorem p28138 : (c6214 a b) * TCGen.eval a b TCGen.B = (c6817 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p2748 a b)) (p2746 a b)) (p2664 a b)) (p2663 a b)) (p2665 a b)) (p21535 a b)) (p25353 a b)) (p25352 a b)) (p24672 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p10934 a b)) (p27613 a b)) (p27418 a b)) (p27417 a b)) rfl
theorem p28139 : (c6817 a b) * TCGen.eval a b TCGen.b = (c6214 a b) := tc_inv a b (p28138 a b)
theorem p28140 : (c7034 a b) * TCGen.eval a b TCGen.B = (c7039 a b) := rfl
theorem p28141 : (c7039 a b) * TCGen.eval a b TCGen.b = (c7034 a b) := tc_inv a b (p28140 a b)
theorem p28142 : (c7039 a b) * TCGen.eval a b TCGen.B = (c7040 a b) := rfl
theorem p28144 : (c7040 a b) * TCGen.eval a b TCGen.a = (c7041 a b) := rfl
theorem p28146 : (c7041 a b) * TCGen.eval a b TCGen.a = (c7042 a b) := rfl
theorem p28148 : (c7042 a b) * TCGen.eval a b TCGen.B = (c7043 a b) := rfl
theorem p28150 : (c7043 a b) * TCGen.eval a b TCGen.B = (c6930 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p2748 a b)) (p2746 a b)) (p2971 a b)) (p2973 a b)) (p28126 a b)) (p28140 a b)) (p28142 a b)) (p28144 a b)) (p28146 a b)) (p28148 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p21204 a b)) (p21206 a b)) (p27719 a b)) (p27785 a b)) rfl
theorem p28151 : (c6930 a b) * TCGen.eval a b TCGen.b = (c7043 a b) := tc_inv a b (p28150 a b)
theorem p28152 : (c6834 a b) * TCGen.eval a b TCGen.b = (c7044 a b) := rfl
theorem p28153 : (c7044 a b) * TCGen.eval a b TCGen.B = (c6834 a b) := tc_inv a b (p28152 a b)
theorem p28154 : (c7044 a b) * TCGen.eval a b TCGen.a = (c7045 a b) := rfl
theorem p28155 : (c7045 a b) * TCGen.eval a b TCGen.A = (c7044 a b) := tc_inv a b (p28154 a b)
theorem p28156 : (c7045 a b) * TCGen.eval a b TCGen.B = (c7046 a b) := rfl
theorem p28157 : (c7046 a b) * TCGen.eval a b TCGen.b = (c7045 a b) := tc_inv a b (p28156 a b)
theorem p28158 : (c7046 a b) * TCGen.eval a b TCGen.a = (c7047 a b) := rfl
theorem p28159 : (c7047 a b) * TCGen.eval a b TCGen.A = (c7046 a b) := tc_inv a b (p28158 a b)
theorem p28160 : (c7047 a b) * TCGen.eval a b TCGen.b = (c7048 a b) := rfl
theorem p28161 : (c7048 a b) * TCGen.eval a b TCGen.B = (c7047 a b) := tc_inv a b (p28160 a b)
theorem p28162 : (c7048 a b) * TCGen.eval a b TCGen.a = (c7049 a b) := rfl
theorem p28163 : (c7049 a b) * TCGen.eval a b TCGen.A = (c7048 a b) := tc_inv a b (p28162 a b)
theorem p28164 : (c7049 a b) * TCGen.eval a b TCGen.B = (c7050 a b) := rfl
theorem p28165 : (c7050 a b) * TCGen.eval a b TCGen.b = (c7049 a b) := tc_inv a b (p28164 a b)
theorem p28166 : (c7050 a b) * TCGen.eval a b TCGen.a = (c6967 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p10934 a b)) (p10936 a b)) (p28089 a b)) (p27476 a b)) (p28152 a b)) (p28154 a b)) (p28156 a b)) (p28158 a b)) (p28160 a b)) (p28162 a b)) (p28164 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p21204 a b)) (p27710 a b)) (p27883 a b)) rfl
theorem p28167 : (c6967 a b) * TCGen.eval a b TCGen.A = (c7050 a b) := tc_inv a b (p28166 a b)
theorem p28168 : (c6215 a b) * TCGen.eval a b TCGen.b = (c7051 a b) := rfl
theorem p28169 : (c7051 a b) * TCGen.eval a b TCGen.B = (c6215 a b) := tc_inv a b (p28168 a b)
theorem p28170 : (c7051 a b) * TCGen.eval a b TCGen.A = (c7052 a b) := rfl
theorem p28171 : (c7052 a b) * TCGen.eval a b TCGen.a = (c7051 a b) := tc_inv a b (p28170 a b)
theorem p28172 : (c7052 a b) * TCGen.eval a b TCGen.b = (c7053 a b) := rfl
theorem p28173 : (c7053 a b) * TCGen.eval a b TCGen.B = (c7052 a b) := tc_inv a b (p28172 a b)
theorem p28174 : (c7053 a b) * TCGen.eval a b TCGen.a = (c7054 a b) := rfl
theorem p28175 : (c7054 a b) * TCGen.eval a b TCGen.A = (c7053 a b) := tc_inv a b (p28174 a b)
theorem p28176 : (c7054 a b) * TCGen.eval a b TCGen.b = (c7055 a b) := rfl
theorem p28177 : (c7055 a b) * TCGen.eval a b TCGen.B = (c7054 a b) := tc_inv a b (p28176 a b)
theorem p28178 : (c7055 a b) * TCGen.eval a b TCGen.A = (c3314 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p10934 a b)) (p27613 a b)) (p28139 a b)) (p24674 a b)) (p28168 a b)) (p28170 a b)) (p28172 a b)) (p28174 a b)) (p28176 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p555 a b)) (p3335 a b)) (p979 a b)) (p13648 a b)) (p10734 a b)) rfl
theorem p28179 : (c3314 a b) * TCGen.eval a b TCGen.a = (c7055 a b) := tc_inv a b (p28178 a b)
theorem p28180 : (c6819 a b) * TCGen.eval a b TCGen.b = (c7056 a b) := rfl
theorem p28182 : (c7056 a b) * TCGen.eval a b TCGen.A = (c7057 a b) := rfl
theorem p28184 : (c7057 a b) * TCGen.eval a b TCGen.B = (c7058 a b) := rfl
theorem p28186 : (c7058 a b) * TCGen.eval a b TCGen.a = (c7059 a b) := rfl
theorem p28188 : (c7059 a b) * TCGen.eval a b TCGen.b = (c7060 a b) := rfl
theorem p28190 : (c7060 a b) * TCGen.eval a b TCGen.A = (c7061 a b) := rfl
theorem p28192 : (c7061 a b) * TCGen.eval a b TCGen.B = (c7062 a b) := rfl
theorem p28193 : (c7062 a b) * TCGen.eval a b TCGen.b = (c7061 a b) := tc_inv a b (p28192 a b)
theorem p28194 : (c7062 a b) * TCGen.eval a b TCGen.a = (c6917 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p10934 a b)) (p27613 a b)) (p27419 a b)) (p27421 a b)) (p28180 a b)) (p28182 a b)) (p28184 a b)) (p28186 a b)) (p28188 a b)) (p28190 a b)) (p28192 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p21204 a b)) (p27744 a b)) (p27748 a b)) rfl
theorem p28195 : (c6917 a b) * TCGen.eval a b TCGen.A = (c7062 a b) := tc_inv a b (p28194 a b)
theorem p28196 : (c6941 a b) * TCGen.eval a b TCGen.b = (c7063 a b) := rfl
theorem p28198 : (c7063 a b) * TCGen.eval a b TCGen.b = (c7064 a b) := rfl
theorem p28199 : (c7064 a b) * TCGen.eval a b TCGen.B = (c7063 a b) := tc_inv a b (p28198 a b)
theorem p28200 : (c7064 a b) * TCGen.eval a b TCGen.a = (c7065 a b) := rfl
theorem p28201 : (c7065 a b) * TCGen.eval a b TCGen.A = (c7064 a b) := tc_inv a b (p28200 a b)
theorem p28202 : (c7065 a b) * TCGen.eval a b TCGen.b = (c6966 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p11964 a b)) (p10934 a b)) (p28078 a b)) (p27851 a b)) (p3240 a b)) (p27814 a b)) (p28196 a b)) (p28198 a b)) (p28200 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c215 a b)) (p555 a b)) (p27729 a b)) (p21207 a b)) (p27710 a b)) (p27883 a b)) (p27881 a b)) rfl
theorem p28203 : (c6966 a b) * TCGen.eval a b TCGen.B = (c7065 a b) := tc_inv a b (p28202 a b)
theorem p28204 : (c6971 a b) * TCGen.eval a b TCGen.a = (c7066 a b) := rfl
theorem p28205 : (c7066 a b) * TCGen.eval a b TCGen.A = (c6971 a b) := tc_inv a b (p28204 a b)
theorem p28207 : (c7021 a b) * TCGen.eval a b TCGen.B = (c7067 a b) := rfl
theorem p28208 : (c7067 a b) * TCGen.eval a b TCGen.b = (c7021 a b) := tc_inv a b (p28207 a b)
theorem p28210 : (c6816 a b) * TCGen.eval a b TCGen.b = (c7068 a b) := rfl
theorem p28211 : (c7068 a b) * TCGen.eval a b TCGen.B = (c6816 a b) := tc_inv a b (p28210 a b)
theorem p28212 : (c7068 a b) * TCGen.eval a b TCGen.a = (c7069 a b) := rfl
theorem p28213 : (c7069 a b) * TCGen.eval a b TCGen.A = (c7068 a b) := tc_inv a b (p28212 a b)
theorem p28214 : (c7069 a b) * TCGen.eval a b TCGen.a = (c4639 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p557 a b)) (p11964 a b)) (p10934 a b)) (p10936 a b)) (p27415 a b)) (p28210 a b)) (p28212 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p21127 a b)) (p21142 a b)) (p16034 a b)) (p16032 a b)) rfl
theorem p28215 : (c4639 a b) * TCGen.eval a b TCGen.A = (c7069 a b) := tc_inv a b (p28214 a b)
theorem p28216 : (c2234 a b) * TCGen.eval a b TCGen.b = (c7070 a b) := rfl
theorem p28217 : (c7070 a b) * TCGen.eval a b TCGen.B = (c2234 a b) := tc_inv a b (p28216 a b)
theorem p28218 : (c7070 a b) * TCGen.eval a b TCGen.a = (c4640 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p557 a b)) (p11964 a b)) (p2748 a b)) (p21136 a b)) (p21629 a b)) (p4511 a b)) (p7450 a b)) (p7452 a b)) (p7454 a b)) (p6966 a b)) (p7081 a b)) (p28216 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p21127 a b)) (p21142 a b)) (p16034 a b)) rfl
theorem p28219 : (c4640 a b) * TCGen.eval a b TCGen.A = (c7070 a b) := tc_inv a b (p28218 a b)
theorem p28220 : (c7023 a b) * TCGen.eval a b TCGen.a = (c7071 a b) := rfl
theorem p28221 : (c7071 a b) * TCGen.eval a b TCGen.A = (c7023 a b) := tc_inv a b (p28220 a b)
theorem p28222 : (c7071 a b) * TCGen.eval a b TCGen.b = (c7072 a b) := rfl
theorem p28224 : (c7072 a b) * TCGen.eval a b TCGen.b = (c7073 a b) := rfl
theorem p28225 : (c7073 a b) * TCGen.eval a b TCGen.B = (c7072 a b) := tc_inv a b (p28224 a b)
theorem p28226 : (c7073 a b) * TCGen.eval a b TCGen.a = (c3900 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p557 a b)) (p11964 a b)) (p10934 a b)) (p28078 a b)) (p28096 a b)) (p28220 a b)) (p28222 a b)) (p28224 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p21127 a b)) (p3039 a b)) (p7792 a b)) (p3094 a b)) (p26970 a b)) (p26972 a b)) (p12873 a b)) rfl
theorem p28227 : (c3900 a b) * TCGen.eval a b TCGen.A = (c7073 a b) := tc_inv a b (p28226 a b)
theorem p28228 : (c7021 a b) * TCGen.eval a b TCGen.A = (c7074 a b) := rfl
theorem p28229 : (c7074 a b) * TCGen.eval a b TCGen.a = (c7021 a b) := tc_inv a b (p28228 a b)
theorem p28231 : (c7071 a b) * TCGen.eval a b TCGen.B = (c7075 a b) := rfl
theorem p28232 : (c7075 a b) * TCGen.eval a b TCGen.b = (c7071 a b) := tc_inv a b (p28231 a b)
theorem p28233 : (c7075 a b) * TCGen.eval a b TCGen.B = (c7073 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p557 a b)) (p11964 a b)) (p11966 a b)) (p27850 a b)) (p28096 a b)) (p28220 a b)) (p28231 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p2660 a b)) (p3042 a b)) (p7792 a b)) (p3094 a b)) (p3236 a b)) (p10449 a b)) (p12873 a b)) (p28227 a b)) rfl
theorem p28234 : (c7073 a b) * TCGen.eval a b TCGen.b = (c7075 a b) := tc_inv a b (p28233 a b)
theorem p28235 : (c6917 a b) * TCGen.eval a b TCGen.a = (c7076 a b) := rfl
theorem p28236 : (c7076 a b) * TCGen.eval a b TCGen.A = (c6917 a b) := tc_inv a b (p28235 a b)
theorem p28237 : (c7076 a b) * TCGen.eval a b TCGen.b = (c7077 a b) := rfl
theorem p28238 : (c7077 a b) * TCGen.eval a b TCGen.B = (c7076 a b) := tc_inv a b (p28237 a b)
theorem p28239 : (c7077 a b) * TCGen.eval a b TCGen.a = (c7078 a b) := rfl
theorem p28240 : (c7078 a b) * TCGen.eval a b TCGen.A = (c7077 a b) := tc_inv a b (p28239 a b)
theorem p28241 : (c7078 a b) * TCGen.eval a b TCGen.B = (c7079 a b) := rfl
theorem p28242 : (c7079 a b) * TCGen.eval a b TCGen.b = (c7078 a b) := tc_inv a b (p28241 a b)
theorem p28243 : (c7079 a b) * TCGen.eval a b TCGen.a = (c3888 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p557 a b)) (p21204 a b)) (p27744 a b)) (p27748 a b)) (p28235 a b)) (p28237 a b)) (p28239 a b)) (p28241 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p2660 a b)) (p1077 a b)) (p2841 a b)) (p2839 a b)) (p17255 a b)) (p18177 a b)) (p22476 a b)) rfl
theorem p28244 : (c3888 a b) * TCGen.eval a b TCGen.A = (c7079 a b) := tc_inv a b (p28243 a b)
theorem p28245 : (c7066 a b) * TCGen.eval a b TCGen.b = (c7080 a b) := rfl
theorem p28246 : (c7080 a b) * TCGen.eval a b TCGen.B = (c7066 a b) := tc_inv a b (p28245 a b)
theorem p28247 : (c7080 a b) * TCGen.eval a b TCGen.A = (c7081 a b) := rfl
theorem p28248 : (c7081 a b) * TCGen.eval a b TCGen.a = (c7080 a b) := tc_inv a b (p28247 a b)
theorem p28249 : (c7081 a b) * TCGen.eval a b TCGen.b = (c7082 a b) := rfl
theorem p28250 : (c7082 a b) * TCGen.eval a b TCGen.B = (c7081 a b) := tc_inv a b (p28249 a b)
theorem p28251 : (c7082 a b) * TCGen.eval a b TCGen.a = (c7083 a b) := rfl
theorem p28252 : (c7083 a b) * TCGen.eval a b TCGen.A = (c7082 a b) := tc_inv a b (p28251 a b)
theorem p28253 : (c7083 a b) * TCGen.eval a b TCGen.b = (c7084 a b) := rfl
theorem p28254 : (c7084 a b) * TCGen.eval a b TCGen.B = (c7083 a b) := tc_inv a b (p28253 a b)
theorem p28255 : (c7084 a b) * TCGen.eval a b TCGen.A = (c7085 a b) := rfl
theorem p28256 : (c7085 a b) * TCGen.eval a b TCGen.a = (c7084 a b) := tc_inv a b (p28255 a b)
theorem p28257 : (c7085 a b) * TCGen.eval a b TCGen.b = (c7086 a b) := rfl
theorem p28258 : (c7086 a b) * TCGen.eval a b TCGen.B = (c7085 a b) := tc_inv a b (p28257 a b)
theorem p28259 : (c7086 a b) * TCGen.eval a b TCGen.a = (c5456 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p557 a b)) (p21204 a b)) (p27710 a b)) (p27893 a b)) (p28204 a b)) (p28245 a b)) (p28247 a b)) (p28249 a b)) (p28251 a b)) (p28253 a b)) (p28255 a b)) (p28257 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p21127 a b)) (p3299 a b)) (p21174 a b)) rfl
theorem p28260 : (c5456 a b) * TCGen.eval a b TCGen.A = (c7086 a b) := tc_inv a b (p28259 a b)
theorem p28261 : (c6967 a b) * TCGen.eval a b TCGen.a = (c7087 a b) := rfl
theorem p28263 : (c7087 a b) * TCGen.eval a b TCGen.b = (c7088 a b) := rfl
theorem p28265 : (c7088 a b) * TCGen.eval a b TCGen.A = (c7089 a b) := rfl
theorem p28267 : (c7089 a b) * TCGen.eval a b TCGen.B = (c7090 a b) := rfl
theorem p28269 : (c7090 a b) * TCGen.eval a b TCGen.a = (c7091 a b) := rfl
theorem p28271 : (c7091 a b) * TCGen.eval a b TCGen.b = (c5332 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p557 a b)) (p21204 a b)) (p27710 a b)) (p27883 a b)) (p28261 a b)) (p28263 a b)) (p28265 a b)) (p28267 a b)) (p28269 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c216 a b)) (p2660 a b)) (p2656 a b)) (p2688 a b)) (p2675 a b)) (p2898 a b)) (p20449 a b)) rfl
theorem p28273 : (c6916 a b) * TCGen.eval a b TCGen.a = (c7092 a b) := rfl
theorem p28275 : (c5306 a b) * TCGen.eval a b TCGen.a = (c7093 a b) := rfl
theorem p28276 : (c7093 a b) * TCGen.eval a b TCGen.A = (c5306 a b) := tc_inv a b (p28275 a b)
theorem p28278 : (c4789 a b) * TCGen.eval a b TCGen.a = (c7094 a b) := rfl
theorem p28279 : (c7094 a b) * TCGen.eval a b TCGen.A = (c4789 a b) := tc_inv a b (p28278 a b)
theorem p28280 : (c7094 a b) * TCGen.eval a b TCGen.b = (c7095 a b) := rfl
theorem p28282 : (c7095 a b) * TCGen.eval a b TCGen.a = (c7096 a b) := rfl
theorem p28284 : (c7096 a b) * TCGen.eval a b TCGen.a = (c3334 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c218 a b)) (p564 a b)) (p3628 a b)) (p4710 a b)) (p19209 a b)) (p28278 a b)) (p28280 a b)) (p28282 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c218 a b)) (p833 a b)) (p3995 a b)) (p10788 a b)) (p10786 a b)) rfl
theorem p28285 : (c3334 a b) * TCGen.eval a b TCGen.A = (c7096 a b) := tc_inv a b (p28284 a b)
theorem p28286 : (c5677 a b) * TCGen.eval a b TCGen.a = (c7097 a b) := rfl
theorem p28287 : (c7097 a b) * TCGen.eval a b TCGen.A = (c5677 a b) := tc_inv a b (p28286 a b)
theorem p28288 : (c7097 a b) * TCGen.eval a b TCGen.a = (c7098 a b) := rfl
theorem p28289 : (c7098 a b) * TCGen.eval a b TCGen.A = (c7097 a b) := tc_inv a b (p28288 a b)
theorem p28290 : (c7098 a b) * TCGen.eval a b TCGen.b = (c7099 a b) := rfl
theorem p28292 : (c7099 a b) * TCGen.eval a b TCGen.a = (c7100 a b) := rfl
theorem p28293 : (c7100 a b) * TCGen.eval a b TCGen.A = (c7099 a b) := tc_inv a b (p28292 a b)
theorem p28294 : (c7100 a b) * TCGen.eval a b TCGen.a = (c7101 a b) := rfl
theorem p28295 : (c7101 a b) * TCGen.eval a b TCGen.A = (c7100 a b) := tc_inv a b (p28294 a b)
theorem p28296 : (c7101 a b) * TCGen.eval a b TCGen.a = (c7102 a b) := rfl
theorem p28297 : (c7102 a b) * TCGen.eval a b TCGen.A = (c7101 a b) := tc_inv a b (p28296 a b)
theorem p28298 : (c7102 a b) * TCGen.eval a b TCGen.b = (c6299 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c218 a b)) (p564 a b)) (p3628 a b)) (p22137 a b)) (p783 a b)) (p22500 a b)) (p28286 a b)) (p28288 a b)) (p28290 a b)) (p28292 a b)) (p28294 a b)) (p28296 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c218 a b)) (p833 a b)) (p3995 a b)) (p10788 a b)) (p24988 a b)) rfl
theorem p28299 : (c6299 a b) * TCGen.eval a b TCGen.B = (c7102 a b) := tc_inv a b (p28298 a b)
theorem p28300 : (c4790 a b) * TCGen.eval a b TCGen.a = (c3351 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c218 a b)) (p564 a b)) (p3628 a b)) (p4710 a b)) (p4712 a b)) (p4713 a b)) (p19209 a b)) (p16451 a b)) (p22772 a b)) (p22773 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c218 a b)) (p564 a b)) (p3878 a b)) (p3874 a b)) (p22172 a b)) (p22173 a b)) (p10826 a b)) rfl
theorem p28302 : (c6639 a b) * TCGen.eval a b TCGen.a = (c1397 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c218 a b)) (p564 a b)) (p566 a b)) (p19018 a b)) (p19248 a b)) (p19688 a b)) (p6859 a b)) (p17164 a b)) (p26758 a b)) (p26542 a b)) (p26544 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c218 a b)) (p563 a b)) (p3519 a b)) (p3557 a b)) (p3676 a b)) (p4172 a b)) rfl
theorem p28303 : (c6639 a b) = (c3657 a b) := tc_col_i a b (p28302 a b) (p12154 a b) rfl
theorem p28304 : (c3657 a b) = (c6639 a b) := tc_sym (p28303 a b)
theorem p28305 : (c6639 a b) = (c3657 a b) := tc_sym (p28304 a b)
theorem p28306 : (c3657 a b) = (c6639 a b) := tc_sym (p28305 a b)
theorem p28307 : (c3657 a b) * TCGen.eval a b TCGen.A = (c6640 a b) := tc_cong a b (p28306 a b) (p26546 a b) rfl
theorem p28308 : (c6640 a b) * TCGen.eval a b TCGen.a = (c3657 a b) := tc_inv a b (p28307 a b)
theorem p28309 : (c3657 a b) = (c6639 a b) := tc_sym (p28305 a b)
theorem p28310 : (c3657 a b) * TCGen.eval a b TCGen.B = (c6638 a b) := tc_cong a b (p28309 a b) (p26545 a b) rfl
theorem p28311 : (c6638 a b) * TCGen.eval a b TCGen.b = (c3657 a b) := tc_inv a b (p28310 a b)
theorem p28312 : (c6948 a b) * TCGen.eval a b TCGen.b = (c6321 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c218 a b)) (p564 a b)) (p566 a b)) (p19021 a b)) (p18606 a b)) (p1941 a b)) (p18751 a b)) (p3090 a b)) (p3040 a b)) (p3299 a b)) (p21164 a b)) (p27830 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c218 a b)) (p833 a b)) (p4006 a b)) (p4033 a b)) (p25042 a b)) rfl
theorem p28313 : (c6321 a b) * TCGen.eval a b TCGen.B = (c6948 a b) := tc_inv a b (p28312 a b)
theorem p28314 : (c7097 a b) * TCGen.eval a b TCGen.b = (c7103 a b) := rfl
theorem p28315 : (c7103 a b) * TCGen.eval a b TCGen.B = (c7097 a b) := tc_inv a b (p28314 a b)
theorem p28316 : (c7103 a b) * TCGen.eval a b TCGen.a = (c7104 a b) := rfl
theorem p28317 : (c7104 a b) * TCGen.eval a b TCGen.A = (c7103 a b) := tc_inv a b (p28316 a b)
theorem p28318 : (c7104 a b) * TCGen.eval a b TCGen.a = (c1536 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p3628 a b)) (p22137 a b)) (p783 a b)) (p22500 a b)) (p28286 a b)) (p28314 a b)) (p28316 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p3878 a b)) (p3874 a b)) (p22172 a b)) (p4694 a b)) rfl
theorem p28319 : (c1536 a b) * TCGen.eval a b TCGen.A = (c7104 a b) := tc_inv a b (p28318 a b)
theorem p28320 : (c6773 a b) * TCGen.eval a b TCGen.B = (c1594 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p3628 a b)) (p22137 a b)) (p784 a b)) (p833 a b)) (p4006 a b)) (p3849 a b)) (p27306 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p566 a b)) (p19021 a b)) (p303 a b)) (p18827 a b)) (p2143 a b)) (p2145 a b)) (p10746 a b)) (p19412 a b)) rfl
theorem p28321 : (c6773 a b) = (c1338 a b) := tc_col_i a b (p28320 a b) (p4950 a b) rfl
theorem p28322 : (c1338 a b) = (c6773 a b) := tc_sym (p28321 a b)
theorem p28323 : (c6773 a b) = (c1338 a b) := tc_sym (p28322 a b)
theorem p28324 : (c1338 a b) = (c6773 a b) := tc_sym (p28323 a b)
theorem p28325 : (c3335 a b) = (c1286 a b) := tc_col a b (p28324 a b) (p10788 a b) (p27307 a b)
theorem p28326 : (c1286 a b) = (c3335 a b) := tc_sym (p28325 a b)
theorem p28327 : (c3335 a b) = (c1286 a b) := tc_sym (p28326 a b)
theorem p28328 : (c1338 a b) = (c6773 a b) := tc_sym (p28323 a b)
theorem p28329 : (c1595 a b) = (c6774 a b) := tc_col a b (p28328 a b) (p4955 a b) (p27308 a b)
theorem p28330 : (c6774 a b) = (c1595 a b) := tc_sym (p28329 a b)
theorem p28331 : (c1286 a b) = (c3335 a b) := tc_sym (p28327 a b)
theorem p28332 : (c1286 a b) * TCGen.eval a b TCGen.a = (c1338 a b) := tc_cong a b (p28331 a b) (p10787 a b) rfl
theorem p28333 : (c1338 a b) * TCGen.eval a b TCGen.A = (c1286 a b) := tc_inv a b (p28332 a b)
theorem p28334 : (c1286 a b) = (c3335 a b) := tc_sym (p28327 a b)
theorem p28335 : (c1285 a b) = (c6299 a b) := tc_col a b (p28334 a b) (p3850 a b) (p24988 a b)
theorem p28336 : (c6299 a b) = (c1285 a b) := tc_sym (p28335 a b)
theorem p28337 : (c1286 a b) = (c3335 a b) := tc_sym (p28327 a b)
theorem p28338 : (c1287 a b) = (c3340 a b) := tc_col a b (p28337 a b) (p3851 a b) (p10800 a b)
theorem p28339 : (c3340 a b) = (c1287 a b) := tc_sym (p28338 a b)
theorem p28340 : (c1286 a b) = (c3335 a b) := tc_sym (p28327 a b)
theorem p28341 : (c1297 a b) = (c3334 a b) := tc_col a b (p28340 a b) (p4014 a b) (p10786 a b)
theorem p28342 : (c3334 a b) = (c1297 a b) := tc_sym (p28341 a b)
theorem p28343 : (c1595 a b) = (c6774 a b) := tc_sym (p28330 a b)
theorem p28344 : (c3930 a b) = (c6775 a b) := tc_col a b (p28343 a b) (p14132 a b) (p27310 a b)
theorem p28345 : (c6775 a b) = (c3930 a b) := tc_sym (p28344 a b)
theorem p28346 : (c1285 a b) = (c6299 a b) := tc_sym (p28336 a b)
theorem p28347 : (c1339 a b) = (c6298 a b) := tc_col a b (p28346 a b) (p4023 a b) (p24986 a b)
theorem p28348 : (c6298 a b) = (c1339 a b) := tc_sym (p28347 a b)
theorem p28349 : (c1285 a b) = (c6299 a b) := tc_sym (p28336 a b)
theorem p28350 : (c1343 a b) = (c7102 a b) := tc_col a b (p28349 a b) (p4033 a b) (p28299 a b)
theorem p28351 : (c7102 a b) = (c1343 a b) := tc_sym (p28350 a b)
theorem p28352 : (c1287 a b) = (c3340 a b) := tc_sym (p28339 a b)
theorem p28353 : (c1287 a b) * TCGen.eval a b TCGen.A = (c6292 a b) := tc_cong a b (p28352 a b) (p24921 a b) rfl
theorem p28354 : (c6292 a b) * TCGen.eval a b TCGen.a = (c1287 a b) := tc_inv a b (p28353 a b)
theorem p28355 : (c1287 a b) = (c3340 a b) := tc_sym (p28339 a b)
theorem p28356 : (c1288 a b) = (c3339 a b) := tc_col a b (p28355 a b) (p3853 a b) (p10798 a b)
theorem p28357 : (c3339 a b) = (c1288 a b) := tc_sym (p28356 a b)
theorem p28358 : (c1297 a b) = (c3334 a b) := tc_sym (p28342 a b)
theorem p28359 : (c1297 a b) * TCGen.eval a b TCGen.a = (c670 a b) := tc_cong a b (p28358 a b) (p22018 a b) rfl
theorem p28360 : (c670 a b) * TCGen.eval a b TCGen.A = (c1297 a b) := tc_inv a b (p28359 a b)
theorem p28361 : (c1297 a b) = (c3334 a b) := tc_sym (p28342 a b)
theorem p28362 : (c1297 a b) * TCGen.eval a b TCGen.A = (c7096 a b) := tc_cong a b (p28361 a b) (p28285 a b) rfl
theorem p28363 : (c7096 a b) * TCGen.eval a b TCGen.a = (c1297 a b) := tc_inv a b (p28362 a b)
theorem p28364 : (c1297 a b) = (c3334 a b) := tc_sym (p28342 a b)
theorem p28365 : (c1298 a b) = (c3333 a b) := tc_col a b (p28364 a b) (p3885 a b) (p10784 a b)
theorem p28366 : (c3333 a b) = (c1298 a b) := tc_sym (p28365 a b)
theorem p28367 : (c3930 a b) = (c6775 a b) := tc_sym (p28345 a b)
theorem p28368 : (c3931 a b) = (c6776 a b) := tc_col a b (p28367 a b) (p12992 a b) (p27312 a b)
theorem p28369 : (c6776 a b) = (c3931 a b) := tc_sym (p28368 a b)
theorem p28370 : (c1339 a b) = (c6298 a b) := tc_sym (p28348 a b)
theorem p28371 : (c6285 a b) = (c6297 a b) := tc_col a b (p28370 a b) (p24896 a b) (p24984 a b)
theorem p28372 : (c6297 a b) = (c6285 a b) := tc_sym (p28371 a b)
theorem p28373 : (c1343 a b) = (c7102 a b) := tc_sym (p28351 a b)
theorem p28374 : (c6321 a b) = (c7101 a b) := tc_col a b (p28373 a b) (p25042 a b) (p28297 a b)
theorem p28375 : (c7101 a b) = (c6321 a b) := tc_sym (p28374 a b)
theorem p28376 : (c1288 a b) = (c3339 a b) := tc_sym (p28357 a b)
theorem p28377 : (c1288 a b) * TCGen.eval a b TCGen.A = (c3338 a b) := tc_cong a b (p28376 a b) (p10796 a b) rfl
theorem p28378 : (c3338 a b) * TCGen.eval a b TCGen.a = (c1288 a b) := tc_inv a b (p28377 a b)
theorem p28379 : (c1298 a b) = (c3333 a b) := tc_sym (p28366 a b)
theorem p28380 : (c1298 a b) * TCGen.eval a b TCGen.A = (c3332 a b) := tc_cong a b (p28379 a b) (p10782 a b) rfl
theorem p28381 : (c3332 a b) * TCGen.eval a b TCGen.a = (c1298 a b) := tc_inv a b (p28380 a b)
theorem p28382 : (c3931 a b) = (c6776 a b) := tc_sym (p28369 a b)
theorem p28383 : (c3932 a b) = (c6777 a b) := tc_col a b (p28382 a b) (p12994 a b) (p27314 a b)
theorem p28384 : (c6777 a b) = (c3932 a b) := tc_sym (p28383 a b)
theorem p28385 : (c6285 a b) = (c6297 a b) := tc_sym (p28372 a b)
theorem p28386 : (c6285 a b) * TCGen.eval a b TCGen.A = (c6296 a b) := tc_cong a b (p28385 a b) (p24982 a b) rfl
theorem p28388 : (c6321 a b) = (c7101 a b) := tc_sym (p28375 a b)
theorem p28389 : (c6321 a b) * TCGen.eval a b TCGen.A = (c7100 a b) := tc_cong a b (p28388 a b) (p28295 a b) rfl
theorem p28391 : (c3932 a b) = (c6777 a b) := tc_sym (p28384 a b)
theorem p28392 : (c3932 a b) * TCGen.eval a b TCGen.b = (c6778 a b) := tc_cong a b (p28391 a b) (p27316 a b) rfl
theorem p28393 : (c6778 a b) * TCGen.eval a b TCGen.B = (c3932 a b) := tc_inv a b (p28392 a b)
theorem p28394 : (c5678 a b) * TCGen.eval a b TCGen.A = (c7105 a b) := rfl
theorem p28395 : (c7105 a b) * TCGen.eval a b TCGen.a = (c5678 a b) := tc_inv a b (p28394 a b)
theorem p28396 : (c5678 a b) * TCGen.eval a b TCGen.a = (c3467 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p3628 a b)) (p22137 a b)) (p783 a b)) (p781 a b)) (p780 a b)) (p22500 a b)) (p22502 a b)) (p28394 a b)) (p28395 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p3628 a b)) (p3772 a b)) (p22167 a b)) (p10754 a b)) (p10753 a b)) (p11185 a b)) rfl
theorem p28397 : (c3467 a b) * TCGen.eval a b TCGen.A = (c5678 a b) := tc_inv a b (p28396 a b)
theorem p28398 : (c5707 a b) * TCGen.eval a b TCGen.b = (c7106 a b) := rfl
theorem p28400 : (c7106 a b) * TCGen.eval a b TCGen.b = (c2382 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p3628 a b)) (p22137 a b)) (p783 a b)) (p10844 a b)) (p11389 a b)) (p22818 a b)) (p28398 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p3878 a b)) (p19084 a b)) (p1948 a b)) (p7054 a b)) (p8007 a b)) (p7160 a b)) (p3478 a b)) (p7864 a b)) rfl
theorem p28401 : (c2382 a b) * TCGen.eval a b TCGen.B = (c7106 a b) := tc_inv a b (p28400 a b)
theorem p28402 : (c5707 a b) * TCGen.eval a b TCGen.B = (c3797 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p3628 a b)) (p22137 a b)) (p22134 a b)) (p22121 a b)) (p11389 a b)) (p22818 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p566 a b)) (p19063 a b)) (p1948 a b)) (p7054 a b)) (p2504 a b)) (p3476 a b)) (p3478 a b)) (p7864 a b)) (p12521 a b)) rfl
theorem p28403 : (c3797 a b) * TCGen.eval a b TCGen.b = (c5707 a b) := tc_inv a b (p28402 a b)
theorem p28404 : (c4798 a b) * TCGen.eval a b TCGen.B = (c7107 a b) := rfl
theorem p28405 : (c7107 a b) * TCGen.eval a b TCGen.b = (c4798 a b) := tc_inv a b (p28404 a b)
theorem p28406 : (c7107 a b) * TCGen.eval a b TCGen.a = (c7108 a b) := rfl
theorem p28407 : (c7108 a b) * TCGen.eval a b TCGen.A = (c7107 a b) := tc_inv a b (p28406 a b)
theorem p28408 : (c7108 a b) * TCGen.eval a b TCGen.B = (c7109 a b) := rfl
theorem p28409 : (c7109 a b) * TCGen.eval a b TCGen.b = (c7108 a b) := tc_inv a b (p28408 a b)
theorem p28410 : (c7109 a b) * TCGen.eval a b TCGen.B = (c1460 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p3628 a b)) (p3772 a b)) (p22813 a b)) (p19190 a b)) (p19209 a b)) (p16468 a b)) (p16470 a b)) (p28404 a b)) (p28406 a b)) (p28408 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c219 a b)) (p566 a b)) (p19063 a b)) (p19085 a b)) (p3874 a b)) (p22175 a b)) rfl
theorem p28411 : (c1460 a b) * TCGen.eval a b TCGen.b = (c7109 a b) := tc_inv a b (p28410 a b)
theorem p28412 : (c3351 a b) * TCGen.eval a b TCGen.B = (c7110 a b) := rfl
theorem p28413 : (c7110 a b) * TCGen.eval a b TCGen.b = (c3351 a b) := tc_inv a b (p28412 a b)
theorem p28415 : (c3270 a b) * TCGen.eval a b TCGen.b = (c7111 a b) := rfl
theorem p28416 : (c7111 a b) * TCGen.eval a b TCGen.B = (c3270 a b) := tc_inv a b (p28415 a b)
theorem p28417 : (c7111 a b) * TCGen.eval a b TCGen.b = (c7112 a b) := rfl
theorem p28418 : (c7112 a b) * TCGen.eval a b TCGen.B = (c7111 a b) := tc_inv a b (p28417 a b)
theorem p28419 : (c7112 a b) * TCGen.eval a b TCGen.a = (c7110 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c220 a b)) (p19018 a b)) (p2143 a b)) (p10619 a b)) (p10621 a b)) (p28415 a b)) (p28417 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c220 a b)) (p567 a b)) (p3878 a b)) (p3874 a b)) (p10826 a b)) (p28412 a b)) rfl
theorem p28420 : (c7110 a b) * TCGen.eval a b TCGen.A = (c7112 a b) := tc_inv a b (p28419 a b)
theorem p28421 : (c4363 a b) * TCGen.eval a b TCGen.B = (c1460 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c220 a b)) (p19018 a b)) (p19248 a b)) (p19946 a b)) (p10621 a b)) (p10623 a b)) (p19967 a b)) (p14899 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c220 a b)) (p19063 a b)) (p19085 a b)) (p3874 a b)) (p22175 a b)) rfl
theorem p28422 : (c4363 a b) = (c7109 a b) := tc_col_i a b (p28421 a b) (p28411 a b) rfl
theorem p28423 : (c7109 a b) = (c4363 a b) := tc_sym (p28422 a b)
theorem p28424 : (c4363 a b) = (c7109 a b) := tc_sym (p28423 a b)
theorem p28425 : (c4364 a b) = (c7108 a b) := tc_col a b (p28424 a b) (p14901 a b) (p28409 a b)
theorem p28426 : (c7108 a b) = (c4364 a b) := tc_sym (p28425 a b)
theorem p28427 : (c4363 a b) = (c7109 a b) := tc_sym (p28423 a b)
theorem p28428 : (c4363 a b) * TCGen.eval a b TCGen.B = (c1460 a b) := tc_cong a b (p28427 a b) (p28410 a b) rfl
theorem p28429 : (c1460 a b) * TCGen.eval a b TCGen.b = (c4363 a b) := tc_inv a b (p28428 a b)
theorem p28430 : (c4364 a b) = (c7108 a b) := tc_sym (p28426 a b)
theorem p28431 : (c4365 a b) = (c7107 a b) := tc_col a b (p28430 a b) (p14903 a b) (p28407 a b)
theorem p28432 : (c7107 a b) = (c4365 a b) := tc_sym (p28431 a b)
theorem p28433 : (c4365 a b) = (c7107 a b) := tc_sym (p28432 a b)
theorem p28434 : (c4365 a b) * TCGen.eval a b TCGen.b = (c4798 a b) := tc_cong a b (p28433 a b) (p28405 a b) rfl
theorem p28435 : (c4798 a b) * TCGen.eval a b TCGen.B = (c4365 a b) := tc_inv a b (p28434 a b)
theorem p28436 : (c5266 a b) * TCGen.eval a b TCGen.a = (c7113 a b) := rfl
theorem p28438 : (c7113 a b) * TCGen.eval a b TCGen.a = (c1549 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c220 a b)) (p19018 a b)) (p18826 a b)) (p6039 a b)) (p5975 a b)) (p1452 a b)) (p7834 a b)) (p7853 a b)) (p19833 a b)) (p28436 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c220 a b)) (p567 a b)) (p3878 a b)) (p3874 a b)) (p22172 a b)) (p4694 a b)) (p4726 a b)) rfl
theorem p28439 : (c1549 a b) * TCGen.eval a b TCGen.A = (c7113 a b) := tc_inv a b (p28438 a b)
theorem p28440 : (c3916 a b) * TCGen.eval a b TCGen.a = (c7114 a b) := rfl
theorem p28442 : (c7114 a b) * TCGen.eval a b TCGen.B = (c7115 a b) := rfl
theorem p28443 : (c7115 a b) * TCGen.eval a b TCGen.b = (c7114 a b) := tc_inv a b (p28442 a b)
theorem p28444 : (c7115 a b) * TCGen.eval a b TCGen.a = (c7116 a b) := rfl
theorem p28445 : (c7116 a b) * TCGen.eval a b TCGen.A = (c7115 a b) := tc_inv a b (p28444 a b)
theorem p28446 : (c7116 a b) * TCGen.eval a b TCGen.b = (c2230 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c220 a b)) (p19018 a b)) (p2143 a b)) (p18832 a b)) (p4949 a b)) (p12913 a b)) (p12915 a b)) (p28440 a b)) (p28442 a b)) (p28444 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c220 a b)) (p19063 a b)) (p1948 a b)) (p1950 a b)) (p6265 a b)) (p22247 a b)) (p22240 a b)) rfl
theorem p28447 : (c2230 a b) * TCGen.eval a b TCGen.B = (c7116 a b) := tc_inv a b (p28446 a b)
theorem p28448 : (c3294 a b) * TCGen.eval a b TCGen.b = (c7117 a b) := rfl
theorem p28449 : (c7117 a b) * TCGen.eval a b TCGen.B = (c3294 a b) := tc_inv a b (p28448 a b)
theorem p28450 : (c7117 a b) * TCGen.eval a b TCGen.a = (c7118 a b) := rfl
theorem p28451 : (c7118 a b) * TCGen.eval a b TCGen.A = (c7117 a b) := tc_inv a b (p28450 a b)
theorem p28452 : (c7118 a b) * TCGen.eval a b TCGen.b = (c3468 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c220 a b)) (p19018 a b)) (p2143 a b)) (p2145 a b)) (p1141 a b)) (p3439 a b)) (p3441 a b)) (p19786 a b)) (p28448 a b)) (p28450 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c220 a b)) (p567 a b)) (p3628 a b)) (p3772 a b)) (p22167 a b)) (p11185 a b)) (p11187 a b)) rfl
theorem p28453 : (c3468 a b) * TCGen.eval a b TCGen.B = (c7118 a b) := tc_inv a b (p28452 a b)
theorem p28454 : (c3356 a b) * TCGen.eval a b TCGen.b = (c940 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c223 a b)) (p19596 a b)) (p814 a b)) (p19613 a b)) (p18454 a b)) (p25821 a b)) (p25505 a b)) (p25498 a b)) (p24995 a b)) (p10840 a b)) (p10838 a b)) (path_step a b (path_nil a b (c223 a b)) (p18928 a b)) rfl
theorem p28455 : (c3356 a b) = (c1249 a b) := tc_col_i a b (p28454 a b) (p19267 a b) rfl
theorem p28456 : (c1249 a b) = (c3356 a b) := tc_sym (p28455 a b)
theorem p28457 : (c3356 a b) = (c1249 a b) := tc_sym (p28456 a b)
theorem p28458 : (c1249 a b) = (c3356 a b) := tc_sym (p28457 a b)
theorem p28459 : (c4195 a b) = (c3357 a b) := tc_col a b (p28458 a b) (p19263 a b) (p10837 a b)
theorem p28460 : (c3357 a b) = (c4195 a b) := tc_sym (p28459 a b)
theorem p28461 : (c4195 a b) = (c3357 a b) := tc_sym (p28460 a b)
theorem p28462 : (c1249 a b) = (c3356 a b) := tc_sym (p28457 a b)
theorem p28463 : (c224 a b) = (c3355 a b) := tc_col a b (p28462 a b) (p19311 a b) (p10836 a b)
theorem p28464 : (c3355 a b) = (c224 a b) := tc_sym (p28463 a b)
theorem p28465 : (c3357 a b) = (c4195 a b) := tc_sym (p28461 a b)
theorem p28466 : (c3357 a b) * TCGen.eval a b TCGen.a = (c1249 a b) := tc_cong a b (p28465 a b) (p19264 a b) rfl
theorem p28467 : (c1249 a b) * TCGen.eval a b TCGen.A = (c3357 a b) := tc_inv a b (p28466 a b)
theorem p28468 : (c3357 a b) = (c4195 a b) := tc_sym (p28461 a b)
theorem p28469 : (c6809 a b) = (c2691 a b) := tc_col a b (p28468 a b) (p27395 a b) (p25742 a b)
theorem p28470 : (c2691 a b) = (c6809 a b) := tc_sym (p28469 a b)
theorem p28471 : (c6809 a b) = (c2691 a b) := tc_sym (p28470 a b)
theorem p28472 : (c224 a b) = (c3355 a b) := tc_sym (p28464 a b)
theorem p28473 : (c225 a b) = (c3354 a b) := tc_col a b (p28472 a b) (p576 a b) (p10834 a b)
theorem p28474 : (c3354 a b) = (c225 a b) := tc_sym (p28473 a b)
theorem p28475 : (c2691 a b) = (c6809 a b) := tc_sym (p28471 a b)
theorem p28476 : (c2690 a b) = (c6820 a b) := tc_col a b (p28475 a b) (p8921 a b) (p27434 a b)
theorem p28477 : (c6820 a b) = (c2690 a b) := tc_sym (p28476 a b)
theorem p28478 : (c2691 a b) = (c6809 a b) := tc_sym (p28471 a b)
theorem p28479 : (c5907 a b) = (c6808 a b) := tc_col a b (p28478 a b) (p23693 a b) (p27393 a b)
theorem p28480 : (c6808 a b) = (c5907 a b) := tc_sym (p28479 a b)
theorem p28481 : (c2691 a b) = (c6809 a b) := tc_sym (p28471 a b)
theorem p28482 : (c2691 a b) * TCGen.eval a b TCGen.B = (c3357 a b) := tc_cong a b (p28481 a b) (p27394 a b) rfl
theorem p28483 : (c3357 a b) * TCGen.eval a b TCGen.b = (c2691 a b) := tc_inv a b (p28482 a b)
theorem p28484 : (c225 a b) = (c3354 a b) := tc_sym (p28474 a b)
theorem p28485 : (c733 a b) = (c3353 a b) := tc_col a b (p28484 a b) (p2168 a b) (p10832 a b)
theorem p28486 : (c3353 a b) = (c733 a b) := tc_sym (p28485 a b)
theorem p28487 : (c2690 a b) = (c6820 a b) := tc_sym (p28477 a b)
theorem p28488 : (c2656 a b) = (c6420 a b) := tc_col a b (p28487 a b) (p8919 a b) (p27432 a b)
theorem p28489 : (c6420 a b) = (c2656 a b) := tc_sym (p28488 a b)
theorem p28490 : (c5907 a b) = (c6808 a b) := tc_sym (p28480 a b)
theorem p28491 : (c5883 a b) = (c6807 a b) := tc_col a b (p28490 a b) (p23691 a b) (p27391 a b)
theorem p28492 : (c6807 a b) = (c5883 a b) := tc_sym (p28491 a b)
theorem p28493 : (c733 a b) = (c3353 a b) := tc_sym (p28486 a b)
theorem p28494 : (c4196 a b) = (c3352 a b) := tc_col a b (p28493 a b) (p14376 a b) (p10830 a b)
theorem p28495 : (c3352 a b) = (c4196 a b) := tc_sym (p28494 a b)
theorem p28496 : (c4196 a b) = (c3352 a b) := tc_sym (p28495 a b)
theorem p28497 : (c2656 a b) = (c6420 a b) := tc_sym (p28489 a b)
theorem p28498 : (c306 a b) = (c6419 a b) := tc_col a b (p28497 a b) (p8824 a b) (p25674 a b)
theorem p28499 : (c6419 a b) = (c306 a b) := tc_sym (p28498 a b)
theorem p28500 : (c2656 a b) = (c6420 a b) := tc_sym (p28489 a b)
theorem p28501 : (c2965 a b) = (c3658 a b) := tc_col a b (p28500 a b) (p9726 a b) (p25675 a b)
theorem p28502 : (c3658 a b) = (c2965 a b) := tc_sym (p28501 a b)
theorem p28503 : (c5883 a b) = (c6807 a b) := tc_sym (p28492 a b)
theorem p28504 : (c1639 a b) = (c5418 a b) := tc_col a b (p28503 a b) (p23494 a b) (p27389 a b)
theorem p28505 : (c5418 a b) = (c1639 a b) := tc_sym (p28504 a b)
theorem p28506 : (c3352 a b) = (c4196 a b) := tc_sym (p28496 a b)
theorem p28507 : (c3352 a b) * TCGen.eval a b TCGen.a = (c4197 a b) := tc_cong a b (p28506 a b) (p14378 a b) rfl
theorem p28508 : (c4197 a b) * TCGen.eval a b TCGen.A = (c3352 a b) := tc_inv a b (p28507 a b)
theorem p28509 : (c3352 a b) = (c4196 a b) := tc_sym (p28496 a b)
theorem p28510 : (c3352 a b) * TCGen.eval a b TCGen.A = (c733 a b) := tc_cong a b (p28509 a b) (p14377 a b) rfl
theorem p28511 : (c733 a b) * TCGen.eval a b TCGen.a = (c3352 a b) := tc_inv a b (p28510 a b)
theorem p28512 : (c3352 a b) = (c4196 a b) := tc_sym (p28496 a b)
theorem p28513 : (c3628 a b) = (c5237 a b) := tc_col a b (p28512 a b) (p11777 a b) (p19383 a b)
theorem p28514 : (c5237 a b) = (c3628 a b) := tc_sym (p28513 a b)
theorem p28515 : (c306 a b) = (c6419 a b) := tc_sym (p28499 a b)
theorem p28516 : (c307 a b) = (c6418 a b) := tc_col a b (p28515 a b) (p806 a b) (p25672 a b)
theorem p28517 : (c6418 a b) = (c307 a b) := tc_sym (p28516 a b)
theorem p28518 : (c2965 a b) = (c3658 a b) := tc_sym (p28502 a b)
theorem p28519 : (c5234 a b) = (c3735 a b) := tc_col a b (p28518 a b) (p19604 a b) (p12363 a b)
theorem p28520 : (c3735 a b) = (c5234 a b) := tc_sym (p28519 a b)
theorem p28521 : (c5234 a b) = (c3735 a b) := tc_sym (p28520 a b)
theorem p28522 : (c2965 a b) = (c3658 a b) := tc_sym (p28502 a b)
theorem p28523 : (c5564 a b) = (c1397 a b) := tc_col a b (p28522 a b) (p21757 a b) (p12157 a b)
theorem p28524 : (c1397 a b) = (c5564 a b) := tc_sym (p28523 a b)
theorem p28525 : (c5564 a b) = (c1397 a b) := tc_sym (p28524 a b)
theorem p28526 : (c2965 a b) = (c3658 a b) := tc_sym (p28502 a b)
theorem p28527 : (c2966 a b) = (c3627 a b) := tc_col a b (p28526 a b) (p9728 a b) (p12171 a b)
theorem p28528 : (c3627 a b) = (c2966 a b) := tc_sym (p28527 a b)
theorem p28529 : (c1639 a b) = (c5418 a b) := tc_sym (p28505 a b)
theorem p28530 : (c1638 a b) = (c5417 a b) := tc_col a b (p28529 a b) (p5068 a b) (p21013 a b)
theorem p28531 : (c5417 a b) = (c1638 a b) := tc_sym (p28530 a b)
theorem p28532 : (c1639 a b) = (c5418 a b) := tc_sym (p28505 a b)
theorem p28533 : (c2680 a b) = (c4653 a b) := tc_col a b (p28532 a b) (p8891 a b) (p21014 a b)
theorem p28534 : (c4653 a b) = (c2680 a b) := tc_sym (p28533 a b)
theorem p28535 : (c3628 a b) = (c5237 a b) := tc_sym (p28514 a b)
theorem p28536 : (c3628 a b) * TCGen.eval a b TCGen.a = (c5636 a b) := tc_cong a b (p28535 a b) (p21998 a b) rfl
theorem p28537 : (c5636 a b) * TCGen.eval a b TCGen.A = (c3628 a b) := tc_inv a b (p28536 a b)
theorem p28538 : (c3628 a b) = (c5237 a b) := tc_sym (p28514 a b)
theorem p28539 : (c3628 a b) * TCGen.eval a b TCGen.A = (c5238 a b) := tc_cong a b (p28538 a b) (p19385 a b) rfl
theorem p28540 : (c5238 a b) * TCGen.eval a b TCGen.a = (c3628 a b) := tc_inv a b (p28539 a b)
theorem p28541 : (c307 a b) = (c6418 a b) := tc_sym (p28517 a b)
theorem p28542 : (c1320 a b) = (c6417 a b) := tc_col a b (p28541 a b) (p9770 a b) (p25670 a b)
theorem p28543 : (c6417 a b) = (c1320 a b) := tc_sym (p28542 a b)
theorem p28544 : (c3735 a b) = (c5234 a b) := tc_sym (p28521 a b)
theorem p28545 : (c3735 a b) * TCGen.eval a b TCGen.A = (c2965 a b) := tc_cong a b (p28544 a b) (p19605 a b) rfl
theorem p28546 : (c2965 a b) * TCGen.eval a b TCGen.a = (c3735 a b) := tc_inv a b (p28545 a b)
theorem p28547 : (c3735 a b) = (c5234 a b) := tc_sym (p28521 a b)
theorem p28548 : (c3734 a b) = (c5235 a b) := tc_col a b (p28547 a b) (p12361 a b) (p19377 a b)
theorem p28549 : (c5235 a b) = (c3734 a b) := tc_sym (p28548 a b)
theorem p28550 : (c1397 a b) = (c5564 a b) := tc_sym (p28525 a b)
theorem p28551 : (c1397 a b) * TCGen.eval a b TCGen.a = (c2965 a b) := tc_cong a b (p28550 a b) (p21758 a b) rfl
theorem p28552 : (c2965 a b) * TCGen.eval a b TCGen.A = (c1397 a b) := tc_inv a b (p28551 a b)
theorem p28553 : (c1397 a b) = (c5564 a b) := tc_sym (p28525 a b)
theorem p28554 : (c1396 a b) = (c5565 a b) := tc_col a b (p28553 a b) (p4170 a b) (p21759 a b)
theorem p28555 : (c5565 a b) = (c1396 a b) := tc_sym (p28554 a b)
theorem p28556 : (c2966 a b) = (c3627 a b) := tc_sym (p28528 a b)
theorem p28557 : (c2967 a b) = (c3552 a b) := tc_col a b (p28556 a b) (p9730 a b) (p11775 a b)
theorem p28558 : (c3552 a b) = (c2967 a b) := tc_sym (p28557 a b)
theorem p28559 : (c2966 a b) = (c3627 a b) := tc_sym (p28528 a b)
theorem p28560 : (c2966 a b) * TCGen.eval a b TCGen.A = (c3660 a b) := tc_cong a b (p28559 a b) (p12167 a b) rfl
theorem p28562 : (c2966 a b) = (c3627 a b) := tc_sym (p28528 a b)
theorem p28563 : (c2966 a b) * TCGen.eval a b TCGen.b = (c3626 a b) := tc_cong a b (p28562 a b) (p11774 a b) rfl
theorem p28564 : (c3626 a b) * TCGen.eval a b TCGen.B = (c2966 a b) := tc_inv a b (p28563 a b)
theorem p28565 : (c1638 a b) = (c5417 a b) := tc_sym (p28531 a b)
theorem p28566 : (c2744 a b) = (c5416 a b) := tc_col a b (p28565 a b) (p9088 a b) (p21011 a b)
theorem p28567 : (c5416 a b) = (c2744 a b) := tc_sym (p28566 a b)
theorem p28568 : (c2680 a b) = (c4653 a b) := tc_sym (p28534 a b)
theorem p28569 : (c2680 a b) * TCGen.eval a b TCGen.a = (c5218 a b) := tc_cong a b (p28568 a b) (p18871 a b) rfl
theorem p28570 : (c5218 a b) * TCGen.eval a b TCGen.A = (c2680 a b) := tc_inv a b (p28569 a b)
theorem p28571 : (c2680 a b) = (c4653 a b) := tc_sym (p28534 a b)
theorem p28572 : (c2681 a b) = (c2828 a b) := tc_col a b (p28571 a b) (p8893 a b) (p18455 a b)
theorem p28573 : (c2828 a b) = (c2681 a b) := tc_sym (p28572 a b)
theorem p28574 : (c2680 a b) = (c4653 a b) := tc_sym (p28534 a b)
theorem p28575 : (c2680 a b) * TCGen.eval a b TCGen.b = (c1262 a b) := tc_cong a b (p28574 a b) (p25821 a b) rfl
theorem p28576 : (c1262 a b) * TCGen.eval a b TCGen.B = (c2680 a b) := tc_inv a b (p28575 a b)
theorem p28577 : (c1320 a b) = (c6417 a b) := tc_sym (p28543 a b)
theorem p28578 : (c5395 a b) = (c6416 a b) := tc_col a b (p28577 a b) (p20706 a b) (p25668 a b)
theorem p28579 : (c6416 a b) = (c5395 a b) := tc_sym (p28578 a b)
theorem p28580 : (c3734 a b) = (c5235 a b) := tc_sym (p28549 a b)
theorem p28581 : (c3734 a b) * TCGen.eval a b TCGen.a = (c5236 a b) := tc_cong a b (p28580 a b) (p19379 a b) rfl
theorem p28582 : (c5236 a b) * TCGen.eval a b TCGen.A = (c3734 a b) := tc_inv a b (p28581 a b)
theorem p28583 : (c1396 a b) = (c5565 a b) := tc_sym (p28555 a b)
theorem p28584 : (c6308 a b) = (c5566 a b) := tc_col a b (p28583 a b) (p25011 a b) (p21761 a b)
theorem p28585 : (c5566 a b) = (c6308 a b) := tc_sym (p28584 a b)
theorem p28586 : (c6308 a b) = (c5566 a b) := tc_sym (p28585 a b)
theorem p28587 : (c2967 a b) = (c3552 a b) := tc_sym (p28558 a b)
theorem p28588 : (c2968 a b) = (c3553 a b) := tc_col a b (p28587 a b) (p9732 a b) (p11491 a b)
theorem p28589 : (c3553 a b) = (c2968 a b) := tc_sym (p28588 a b)
theorem p28590 : (c2967 a b) = (c3552 a b) := tc_sym (p28558 a b)
theorem p28591 : (c2967 a b) * TCGen.eval a b TCGen.b = (c1336 a b) := tc_cong a b (p28590 a b) (p11490 a b) rfl
theorem p28592 : (c1336 a b) * TCGen.eval a b TCGen.B = (c2967 a b) := tc_inv a b (p28591 a b)
theorem p28593 : (c2967 a b) = (c3552 a b) := tc_sym (p28558 a b)
theorem p28594 : (c2967 a b) * TCGen.eval a b TCGen.B = (c3582 a b) := tc_cong a b (p28593 a b) (p11557 a b) rfl
theorem p28595 : (c3582 a b) * TCGen.eval a b TCGen.b = (c2967 a b) := tc_inv a b (p28594 a b)
theorem p28596 : (c2744 a b) = (c5416 a b) := tc_sym (p28567 a b)
theorem p28597 : (c5856 a b) = (c5415 a b) := tc_col a b (p28596 a b) (p23428 a b) (p21009 a b)
theorem p28598 : (c5415 a b) = (c5856 a b) := tc_sym (p28597 a b)
theorem p28599 : (c5856 a b) = (c5415 a b) := tc_sym (p28598 a b)
theorem p28600 : (c2681 a b) = (c2828 a b) := tc_sym (p28573 a b)
theorem p28601 : (c2681 a b) * TCGen.eval a b TCGen.A = (c2829 a b) := tc_cong a b (p28600 a b) (p9310 a b) rfl
theorem p28602 : (c2829 a b) * TCGen.eval a b TCGen.a = (c2681 a b) := tc_inv a b (p28601 a b)
theorem p28603 : (c2681 a b) = (c2828 a b) := tc_sym (p28573 a b)
theorem p28604 : (c2681 a b) * TCGen.eval a b TCGen.b = (c899 a b) := tc_cong a b (p28603 a b) (p18538 a b) rfl
theorem p28605 : (c899 a b) * TCGen.eval a b TCGen.B = (c2681 a b) := tc_inv a b (p28604 a b)
theorem p28606 : (c2681 a b) = (c2828 a b) := tc_sym (p28573 a b)
theorem p28607 : (c2682 a b) = (c311 a b) := tc_col a b (p28606 a b) (p8895 a b) (p19614 a b)
theorem p28608 : (c311 a b) = (c2682 a b) := tc_sym (p28607 a b)
theorem p28609 : (c2682 a b) = (c311 a b) := tc_sym (p28608 a b)
theorem p28610 : (c5395 a b) = (c6416 a b) := tc_sym (p28579 a b)
theorem p28611 : (c5395 a b) * TCGen.eval a b TCGen.a = (c6472 a b) := tc_cong a b (p28610 a b) (p26039 a b) rfl
theorem p28612 : (c6472 a b) * TCGen.eval a b TCGen.A = (c5395 a b) := tc_inv a b (p28611 a b)
theorem p28613 : (c5395 a b) = (c6416 a b) := tc_sym (p28579 a b)
theorem p28614 : (c5395 a b) * TCGen.eval a b TCGen.A = (c6415 a b) := tc_cong a b (p28613 a b) (p25666 a b) rfl
theorem p28615 : (c6415 a b) * TCGen.eval a b TCGen.a = (c5395 a b) := tc_inv a b (p28614 a b)
theorem p28616 : (c5395 a b) = (c6416 a b) := tc_sym (p28579 a b)
theorem p28617 : (c2872 a b) = (c1449 a b) := tc_col a b (p28616 a b) (p20704 a b) (p26262 a b)
theorem p28618 : (c1449 a b) = (c2872 a b) := tc_sym (p28617 a b)
theorem p28619 : (c2872 a b) = (c1449 a b) := tc_sym (p28618 a b)
theorem p28620 : (c5566 a b) = (c6308 a b) := tc_sym (p28586 a b)
theorem p28621 : (c5566 a b) * TCGen.eval a b TCGen.a = (c6860 a b) := tc_cong a b (p28620 a b) (p27542 a b) rfl
theorem p28622 : (c6860 a b) * TCGen.eval a b TCGen.A = (c5566 a b) := tc_inv a b (p28621 a b)
theorem p28623 : (c5566 a b) = (c6308 a b) := tc_sym (p28586 a b)
theorem p28624 : (c5566 a b) * TCGen.eval a b TCGen.A = (c1396 a b) := tc_cong a b (p28623 a b) (p25012 a b) rfl
theorem p28625 : (c1396 a b) * TCGen.eval a b TCGen.a = (c5566 a b) := tc_inv a b (p28624 a b)
theorem p28626 : (c5566 a b) = (c6308 a b) := tc_sym (p28586 a b)
theorem p28627 : (c5567 a b) = (c6309 a b) := tc_col a b (p28626 a b) (p21763 a b) (p25013 a b)
theorem p28628 : (c6309 a b) = (c5567 a b) := tc_sym (p28627 a b)
theorem p28629 : (c5566 a b) = (c6308 a b) := tc_sym (p28586 a b)
theorem p28630 : (c5566 a b) * TCGen.eval a b TCGen.B = (c6815 a b) := tc_cong a b (p28629 a b) (p27411 a b) rfl
theorem p28631 : (c6815 a b) * TCGen.eval a b TCGen.b = (c5566 a b) := tc_inv a b (p28630 a b)
theorem p28632 : (c2968 a b) = (c3553 a b) := tc_sym (p28589 a b)
theorem p28633 : (c2968 a b) * TCGen.eval a b TCGen.a = (c3701 a b) := tc_cong a b (p28632 a b) (p12266 a b) rfl
theorem p28635 : (c2968 a b) = (c3553 a b) := tc_sym (p28589 a b)
theorem p28636 : (c2969 a b) = (c3554 a b) := tc_col a b (p28635 a b) (p9734 a b) (p11493 a b)
theorem p28637 : (c3554 a b) = (c2969 a b) := tc_sym (p28636 a b)
theorem p28638 : (c2968 a b) = (c3553 a b) := tc_sym (p28589 a b)
theorem p28639 : (c2968 a b) * TCGen.eval a b TCGen.B = (c3642 a b) := tc_cong a b (p28638 a b) (p11986 a b) rfl
theorem p28640 : (c3642 a b) * TCGen.eval a b TCGen.b = (c2968 a b) := tc_inv a b (p28639 a b)
theorem p28641 : (c5415 a b) = (c5856 a b) := tc_sym (p28599 a b)
theorem p28642 : (c5415 a b) * TCGen.eval a b TCGen.a = (c5903 a b) := tc_cong a b (p28641 a b) (p23680 a b) rfl
theorem p28643 : (c5903 a b) * TCGen.eval a b TCGen.A = (c5415 a b) := tc_inv a b (p28642 a b)
theorem p28644 : (c5415 a b) = (c5856 a b) := tc_sym (p28599 a b)
theorem p28645 : (c5415 a b) * TCGen.eval a b TCGen.A = (c2744 a b) := tc_cong a b (p28644 a b) (p23429 a b) rfl
theorem p28646 : (c2744 a b) * TCGen.eval a b TCGen.a = (c5415 a b) := tc_inv a b (p28645 a b)
theorem p28647 : (c311 a b) = (c2682 a b) := tc_sym (p28609 a b)
theorem p28648 : (c383 a b) = (c2683 a b) := tc_col a b (p28647 a b) (p19607 a b) (p8897 a b)
theorem p28649 : (c2683 a b) = (c383 a b) := tc_sym (p28648 a b)
theorem p28650 : (c311 a b) = (c2682 a b) := tc_sym (p28609 a b)
theorem p28651 : (c311 a b) * TCGen.eval a b TCGen.b = (c2681 a b) := tc_cong a b (p28650 a b) (p8896 a b) rfl
theorem p28652 : (c2681 a b) * TCGen.eval a b TCGen.B = (c311 a b) := tc_inv a b (p28651 a b)
theorem p28653 : (c1449 a b) = (c2872 a b) := tc_sym (p28619 a b)
theorem p28654 : (c1448 a b) = (c5821 a b) := tc_col a b (p28653 a b) (p4341 a b) (p23295 a b)
theorem p28655 : (c5821 a b) = (c1448 a b) := tc_sym (p28654 a b)
theorem p28656 : (c1449 a b) = (c2872 a b) := tc_sym (p28619 a b)
theorem p28657 : (c6546 a b) = (c2871 a b) := tc_col a b (p28656 a b) (p26258 a b) (p9445 a b)
theorem p28658 : (c2871 a b) = (c6546 a b) := tc_sym (p28657 a b)
theorem p28659 : (c6546 a b) = (c2871 a b) := tc_sym (p28658 a b)
theorem p28660 : (c1449 a b) = (c2872 a b) := tc_sym (p28619 a b)
theorem p28661 : (c1449 a b) * TCGen.eval a b TCGen.b = (c5395 a b) := tc_cong a b (p28660 a b) (p20703 a b) rfl
theorem p28662 : (c5395 a b) * TCGen.eval a b TCGen.B = (c1449 a b) := tc_inv a b (p28661 a b)
theorem p28663 : (c1449 a b) = (c2872 a b) := tc_sym (p28619 a b)
theorem p28664 : (c1450 a b) = (c1321 a b) := tc_col a b (p28663 a b) (p4342 a b) (p19577 a b)
theorem p28665 : (c1321 a b) = (c1450 a b) := tc_sym (p28664 a b)
theorem p28666 : (c1450 a b) = (c1321 a b) := tc_sym (p28665 a b)
theorem p28667 : (c5567 a b) = (c6309 a b) := tc_sym (p28628 a b)
theorem p28668 : (c5567 a b) * TCGen.eval a b TCGen.a = (c6310 a b) := tc_cong a b (p28667 a b) (p25015 a b) rfl
theorem p28669 : (c6310 a b) * TCGen.eval a b TCGen.A = (c5567 a b) := tc_inv a b (p28668 a b)
theorem p28670 : (c5567 a b) = (c6309 a b) := tc_sym (p28628 a b)
theorem p28671 : (c5567 a b) * TCGen.eval a b TCGen.b = (c6857 a b) := tc_cong a b (p28670 a b) (p27534 a b) rfl
theorem p28672 : (c6857 a b) * TCGen.eval a b TCGen.B = (c5567 a b) := tc_inv a b (p28671 a b)
theorem p28673 : (c2969 a b) = (c3554 a b) := tc_sym (p28637 a b)
theorem p28674 : (c2969 a b) * TCGen.eval a b TCGen.a = (c3555 a b) := tc_cong a b (p28673 a b) (p11495 a b) rfl
theorem p28676 : (c2969 a b) = (c3554 a b) := tc_sym (p28637 a b)
theorem p28677 : (c4994 a b) = (c6711 a b) := tc_col a b (p28676 a b) (p17049 a b) (p26852 a b)
theorem p28678 : (c6711 a b) = (c4994 a b) := tc_sym (p28677 a b)
theorem p28679 : (c2969 a b) = (c3554 a b) := tc_sym (p28637 a b)
theorem p28680 : (c2970 a b) = (c3698 a b) := tc_col a b (p28679 a b) (p9736 a b) (p12258 a b)
theorem p28681 : (c3698 a b) = (c2970 a b) := tc_sym (p28680 a b)
theorem p28682 : (c383 a b) = (c2683 a b) := tc_sym (p28649 a b)
theorem p28683 : (c1036 a b) = (c2684 a b) := tc_col a b (p28682 a b) (p3079 a b) (p8899 a b)
theorem p28684 : (c2684 a b) = (c1036 a b) := tc_sym (p28683 a b)
theorem p28685 : (c1448 a b) = (c5821 a b) := tc_sym (p28655 a b)
theorem p28686 : (c1447 a b) = (c5822 a b) := tc_col a b (p28685 a b) (p4339 a b) (p23297 a b)
theorem p28687 : (c5822 a b) = (c1447 a b) := tc_sym (p28686 a b)
theorem p28688 : (c2871 a b) = (c6546 a b) := tc_sym (p28659 a b)
theorem p28689 : (c2871 a b) * TCGen.eval a b TCGen.a = (c1449 a b) := tc_cong a b (p28688 a b) (p26259 a b) rfl
theorem p28690 : (c1449 a b) * TCGen.eval a b TCGen.A = (c2871 a b) := tc_inv a b (p28689 a b)
theorem p28691 : (c1321 a b) = (c1450 a b) := tc_sym (p28666 a b)
theorem p28692 : (c1382 a b) = (c1451 a b) := tc_col a b (p28691 a b) (p19573 a b) (p4344 a b)
theorem p28693 : (c1451 a b) = (c1382 a b) := tc_sym (p28692 a b)
theorem p28694 : (c1321 a b) = (c1450 a b) := tc_sym (p28666 a b)
theorem p28695 : (c1321 a b) * TCGen.eval a b TCGen.b = (c1449 a b) := tc_cong a b (p28694 a b) (p4343 a b) rfl
theorem p28696 : (c1449 a b) * TCGen.eval a b TCGen.B = (c1321 a b) := tc_inv a b (p28695 a b)
theorem p28697 : (c4994 a b) = (c6711 a b) := tc_sym (p28678 a b)
theorem p28698 : (c4993 a b) = (c6710 a b) := tc_col a b (p28697 a b) (p17047 a b) (p26850 a b)
theorem p28699 : (c6710 a b) = (c4993 a b) := tc_sym (p28698 a b)
theorem p28700 : (c2970 a b) = (c3698 a b) := tc_sym (p28681 a b)
theorem p28701 : (c2886 a b) = (c3839 a b) := tc_col a b (p28700 a b) (p9738 a b) (p12675 a b)
theorem p28702 : (c3839 a b) = (c2886 a b) := tc_sym (p28701 a b)
theorem p28703 : (c2970 a b) = (c3698 a b) := tc_sym (p28681 a b)
theorem p28704 : (c2974 a b) = (c3642 a b) := tc_col a b (p28703 a b) (p9749 a b) (p12602 a b)
theorem p28705 : (c3642 a b) = (c2974 a b) := tc_sym (p28704 a b)
theorem p28706 : (c1036 a b) = (c2684 a b) := tc_sym (p28684 a b)
theorem p28707 : (c1865 a b) = (c2685 a b) := tc_col a b (p28706 a b) (p5830 a b) (p8901 a b)
theorem p28708 : (c2685 a b) = (c1865 a b) := tc_sym (p28707 a b)
theorem p28709 : (c1447 a b) = (c5822 a b) := tc_sym (p28687 a b)
theorem p28710 : (c6425 a b) = (c5823 a b) := tc_col a b (p28709 a b) (p25744 a b) (p23299 a b)
theorem p28711 : (c5823 a b) = (c6425 a b) := tc_sym (p28710 a b)
theorem p28712 : (c6425 a b) = (c5823 a b) := tc_sym (p28711 a b)
theorem p28713 : (c1382 a b) = (c1451 a b) := tc_sym (p28693 a b)
theorem p28714 : (c1500 a b) = (c1452 a b) := tc_col a b (p28713 a b) (p8595 a b) (p4346 a b)
theorem p28715 : (c1452 a b) = (c1500 a b) := tc_sym (p28714 a b)
theorem p28716 : (c1500 a b) = (c1452 a b) := tc_sym (p28715 a b)
theorem p28717 : (c4993 a b) = (c6710 a b) := tc_sym (p28699 a b)
theorem p28718 : (c4993 a b) * TCGen.eval a b TCGen.b = (c6709 a b) := tc_cong a b (p28717 a b) (p26848 a b) rfl
theorem p28719 : (c6709 a b) * TCGen.eval a b TCGen.B = (c4993 a b) := tc_inv a b (p28718 a b)
theorem p28720 : (c2886 a b) = (c3839 a b) := tc_sym (p28702 a b)
theorem p28721 : (c2951 a b) = (c3840 a b) := tc_col a b (p28720 a b) (p9679 a b) (p12677 a b)
theorem p28722 : (c3840 a b) = (c2951 a b) := tc_sym (p28721 a b)
theorem p28723 : (c2974 a b) = (c3642 a b) := tc_sym (p28705 a b)
theorem p28724 : (c2974 a b) * TCGen.eval a b TCGen.a = (c2518 a b) := tc_cong a b (p28723 a b) (p11988 a b) rfl
theorem p28725 : (c2518 a b) * TCGen.eval a b TCGen.A = (c2974 a b) := tc_inv a b (p28724 a b)
theorem p28726 : (c2974 a b) = (c3642 a b) := tc_sym (p28705 a b)
theorem p28727 : (c2974 a b) * TCGen.eval a b TCGen.A = (c3826 a b) := tc_cong a b (p28726 a b) (p12644 a b) rfl
theorem p28728 : (c3826 a b) * TCGen.eval a b TCGen.a = (c2974 a b) := tc_inv a b (p28727 a b)
theorem p28729 : (c2974 a b) = (c3642 a b) := tc_sym (p28705 a b)
theorem p28730 : (c2973 a b) = (c2968 a b) := tc_col a b (p28729 a b) (p9747 a b) (p28640 a b)
theorem p28731 : (c2968 a b) = (c2973 a b) := tc_sym (p28730 a b)
theorem p28732 : (c2973 a b) = (c2968 a b) := tc_sym (p28731 a b)
theorem p28733 : (c1865 a b) = (c2685 a b) := tc_sym (p28708 a b)
theorem p28734 : (c1865 a b) * TCGen.eval a b TCGen.A = (c6348 a b) := tc_cong a b (p28733 a b) (p25134 a b) rfl
theorem p28735 : (c6348 a b) * TCGen.eval a b TCGen.a = (c1865 a b) := tc_inv a b (p28734 a b)
theorem p28736 : (c1865 a b) = (c2685 a b) := tc_sym (p28708 a b)
theorem p28737 : (c1864 a b) = (c5987 a b) := tc_col a b (p28736 a b) (p5784 a b) (p23977 a b)
theorem p28738 : (c5987 a b) = (c1864 a b) := tc_sym (p28737 a b)
theorem p28739 : (c1865 a b) = (c2685 a b) := tc_sym (p28708 a b)
theorem p28740 : (c1865 a b) * TCGen.eval a b TCGen.B = (c2612 a b) := tc_cong a b (p28739 a b) (p23805 a b) rfl
theorem p28741 : (c2612 a b) * TCGen.eval a b TCGen.b = (c1865 a b) := tc_inv a b (p28740 a b)
theorem p28742 : (c5823 a b) = (c6425 a b) := tc_sym (p28712 a b)
theorem p28743 : (c5823 a b) * TCGen.eval a b TCGen.a = (c838 a b) := tc_cong a b (p28742 a b) (p25956 a b) rfl
theorem p28744 : (c838 a b) * TCGen.eval a b TCGen.A = (c5823 a b) := tc_inv a b (p28743 a b)
theorem p28745 : (c5823 a b) = (c6425 a b) := tc_sym (p28712 a b)
theorem p28746 : (c5823 a b) * TCGen.eval a b TCGen.A = (c1447 a b) := tc_cong a b (p28745 a b) (p25745 a b) rfl
theorem p28747 : (c1447 a b) * TCGen.eval a b TCGen.a = (c5823 a b) := tc_inv a b (p28746 a b)
theorem p28748 : (c5823 a b) = (c6425 a b) := tc_sym (p28712 a b)
theorem p28749 : (c5824 a b) = (c6482 a b) := tc_col a b (p28748 a b) (p23301 a b) (p26071 a b)
theorem p28750 : (c6482 a b) = (c5824 a b) := tc_sym (p28749 a b)
theorem p28751 : (c5823 a b) = (c6425 a b) := tc_sym (p28712 a b)
theorem p28752 : (c5823 a b) * TCGen.eval a b TCGen.B = (c6405 a b) := tc_cong a b (p28751 a b) (p25746 a b) rfl
theorem p28753 : (c6405 a b) * TCGen.eval a b TCGen.b = (c5823 a b) := tc_inv a b (p28752 a b)
theorem p28754 : (c1452 a b) = (c1500 a b) := tc_sym (p28716 a b)
theorem p28755 : (c1452 a b) * TCGen.eval a b TCGen.a = (c394 a b) := tc_cong a b (p28754 a b) (p4522 a b) rfl
theorem p28756 : (c394 a b) * TCGen.eval a b TCGen.A = (c1452 a b) := tc_inv a b (p28755 a b)
theorem p28757 : (c1452 a b) = (c1500 a b) := tc_sym (p28716 a b)
theorem p28758 : (c1453 a b) = (c2806 a b) := tc_col a b (p28757 a b) (p4348 a b) (p9259 a b)
theorem p28759 : (c2806 a b) = (c1453 a b) := tc_sym (p28758 a b)
theorem p28760 : (c1452 a b) = (c1500 a b) := tc_sym (p28716 a b)
theorem p28761 : (c1452 a b) * TCGen.eval a b TCGen.b = (c2607 a b) := tc_cong a b (p28760 a b) (p8600 a b) rfl
theorem p28762 : (c2607 a b) * TCGen.eval a b TCGen.B = (c1452 a b) := tc_inv a b (p28761 a b)
theorem p28763 : (c1452 a b) = (c1500 a b) := tc_sym (p28716 a b)
theorem p28764 : (c1452 a b) * TCGen.eval a b TCGen.B = (c1382 a b) := tc_cong a b (p28763 a b) (p8596 a b) rfl
theorem p28765 : (c1382 a b) * TCGen.eval a b TCGen.b = (c1452 a b) := tc_inv a b (p28764 a b)
theorem p28766 : (c2951 a b) = (c3840 a b) := tc_sym (p28722 a b)
theorem p28767 : (c3888 a b) = (c3841 a b) := tc_col a b (p28766 a b) (p12844 a b) (p12679 a b)
theorem p28768 : (c3841 a b) = (c3888 a b) := tc_sym (p28767 a b)
theorem p28769 : (c3888 a b) = (c3841 a b) := tc_sym (p28768 a b)
theorem p28770 : (c2968 a b) = (c2973 a b) := tc_sym (p28732 a b)
theorem p28771 : (c2967 a b) = (c2972 a b) := tc_col a b (p28770 a b) (p9733 a b) (p9745 a b)
theorem p28772 : (c2972 a b) = (c2967 a b) := tc_sym (p28771 a b)
theorem p28773 : (c2968 a b) = (c2973 a b) := tc_sym (p28732 a b)
theorem p28774 : (c2968 a b) * TCGen.eval a b TCGen.B = (c2974 a b) := tc_cong a b (p28773 a b) (p9746 a b) rfl
theorem p28775 : (c2974 a b) * TCGen.eval a b TCGen.b = (c2968 a b) := tc_inv a b (p28774 a b)
theorem p28776 : (c1864 a b) = (c5987 a b) := tc_sym (p28738 a b)
theorem p28777 : (c1864 a b) * TCGen.eval a b TCGen.a = (c6054 a b) := tc_cong a b (p28776 a b) (p24240 a b) rfl
theorem p28778 : (c6054 a b) * TCGen.eval a b TCGen.A = (c1864 a b) := tc_inv a b (p28777 a b)
theorem p28779 : (c1864 a b) = (c5987 a b) := tc_sym (p28738 a b)
theorem p28780 : (c1864 a b) * TCGen.eval a b TCGen.b = (c2645 a b) := tc_cong a b (p28779 a b) (p24156 a b) rfl
theorem p28781 : (c2645 a b) * TCGen.eval a b TCGen.B = (c1864 a b) := tc_inv a b (p28780 a b)
theorem p28782 : (c5824 a b) = (c6482 a b) := tc_sym (p28750 a b)
theorem p28783 : (c5825 a b) = (c6483 a b) := tc_col a b (p28782 a b) (p23303 a b) (p26073 a b)
theorem p28784 : (c6483 a b) = (c5825 a b) := tc_sym (p28783 a b)
theorem p28785 : (c5824 a b) = (c6482 a b) := tc_sym (p28750 a b)
theorem p28786 : (c5824 a b) * TCGen.eval a b TCGen.A = (c6525 a b) := tc_cong a b (p28785 a b) (p26176 a b) rfl
theorem p28787 : (c6525 a b) * TCGen.eval a b TCGen.a = (c5824 a b) := tc_inv a b (p28786 a b)
theorem p28788 : (c5824 a b) = (c6482 a b) := tc_sym (p28750 a b)
theorem p28789 : (c5824 a b) * TCGen.eval a b TCGen.b = (c6464 a b) := tc_cong a b (p28788 a b) (p26185 a b) rfl
theorem p28790 : (c6464 a b) * TCGen.eval a b TCGen.B = (c5824 a b) := tc_inv a b (p28789 a b)
theorem p28791 : (c1453 a b) = (c2806 a b) := tc_sym (p28759 a b)
theorem p28792 : (c1453 a b) * TCGen.eval a b TCGen.A = (c2849 a b) := tc_cong a b (p28791 a b) (p9391 a b) rfl
theorem p28793 : (c2849 a b) * TCGen.eval a b TCGen.a = (c1453 a b) := tc_inv a b (p28792 a b)
theorem p28794 : (c1453 a b) = (c2806 a b) := tc_sym (p28759 a b)
theorem p28795 : (c1453 a b) * TCGen.eval a b TCGen.b = (c2811 a b) := tc_cong a b (p28794 a b) (p9271 a b) rfl
theorem p28796 : (c2811 a b) * TCGen.eval a b TCGen.B = (c1453 a b) := tc_inv a b (p28795 a b)
theorem p28797 : (c1453 a b) = (c2806 a b) := tc_sym (p28759 a b)
theorem p28798 : (c1454 a b) = (c2805 a b) := tc_col a b (p28797 a b) (p4350 a b) (p9257 a b)
theorem p28799 : (c2805 a b) = (c1454 a b) := tc_sym (p28798 a b)
theorem p28800 : (c3841 a b) = (c3888 a b) := tc_sym (p28769 a b)
theorem p28801 : (c3841 a b) * TCGen.eval a b TCGen.a = (c2951 a b) := tc_cong a b (p28800 a b) (p12843 a b) rfl
theorem p28803 : (c3841 a b) = (c3888 a b) := tc_sym (p28769 a b)
theorem p28804 : (c3841 a b) * TCGen.eval a b TCGen.A = (c7079 a b) := tc_cong a b (p28803 a b) (p28244 a b) rfl
theorem p28806 : (c3841 a b) = (c3888 a b) := tc_sym (p28769 a b)
theorem p28807 : (c3841 a b) * TCGen.eval a b TCGen.b = (c2544 a b) := tc_cong a b (p28806 a b) (p22475 a b) rfl
theorem p28808 : (c2544 a b) * TCGen.eval a b TCGen.B = (c3841 a b) := tc_inv a b (p28807 a b)
theorem p28812 : (c2967 a b) = (c2972 a b) := tc_sym (p28772 a b)
theorem p28813 : (c2966 a b) = (c2971 a b) := tc_col a b (p28812 a b) (p9731 a b) (p9743 a b)
theorem p28814 : (c2971 a b) = (c2966 a b) := tc_sym (p28813 a b)
theorem p28815 : (c5825 a b) = (c6483 a b) := tc_sym (p28784 a b)
theorem p28816 : (c5825 a b) * TCGen.eval a b TCGen.a = (c6484 a b) := tc_cong a b (p28815 a b) (p26075 a b) rfl
theorem p28817 : (c6484 a b) * TCGen.eval a b TCGen.A = (c5825 a b) := tc_inv a b (p28816 a b)
theorem p28818 : (c5825 a b) = (c6483 a b) := tc_sym (p28784 a b)
theorem p28819 : (c5825 a b) * TCGen.eval a b TCGen.b = (c6526 a b) := tc_cong a b (p28818 a b) (p26193 a b) rfl
theorem p28820 : (c6526 a b) * TCGen.eval a b TCGen.B = (c5825 a b) := tc_inv a b (p28819 a b)
theorem p28821 : (c5825 a b) = (c6483 a b) := tc_sym (p28784 a b)
theorem p28822 : (c2270 a b) = (c2442 a b) := tc_col a b (p28821 a b) (p23305 a b) (p26197 a b)
theorem p28823 : (c2442 a b) = (c2270 a b) := tc_sym (p28822 a b)
theorem p28824 : (c1454 a b) = (c2805 a b) := tc_sym (p28799 a b)
theorem p28825 : (c1454 a b) * TCGen.eval a b TCGen.B = (c2804 a b) := tc_cong a b (p28824 a b) (p9255 a b) rfl
theorem p28826 : (c2804 a b) * TCGen.eval a b TCGen.b = (c1454 a b) := tc_inv a b (p28825 a b)
theorem p28830 : (c2966 a b) = (c2971 a b) := tc_sym (p28814 a b)
theorem p28831 : (c3626 a b) = (c2690 a b) := tc_col a b (p28830 a b) (p28563 a b) (p9741 a b)
theorem p28832 : (c2690 a b) = (c3626 a b) := tc_sym (p28831 a b)
theorem p28833 : (c3626 a b) = (c2690 a b) := tc_sym (p28832 a b)
theorem p28834 : (c2270 a b) = (c2442 a b) := tc_sym (p28823 a b)
theorem p28835 : (c726 a b) = (c6759 a b) := tc_col a b (p28834 a b) (p21314 a b) (p27265 a b)
theorem p28836 : (c6759 a b) = (c726 a b) := tc_sym (p28835 a b)
theorem p28837 : (c2270 a b) = (c2442 a b) := tc_sym (p28823 a b)
theorem p28838 : (c2270 a b) * TCGen.eval a b TCGen.A = (c2441 a b) := tc_cong a b (p28837 a b) (p7989 a b) rfl
theorem p28839 : (c2441 a b) * TCGen.eval a b TCGen.a = (c2270 a b) := tc_inv a b (p28838 a b)
theorem p28840 : (c2270 a b) = (c2442 a b) := tc_sym (p28823 a b)
theorem p28841 : (c2231 a b) = (c2443 a b) := tc_col a b (p28840 a b) (p7179 a b) (p7990 a b)
theorem p28842 : (c2443 a b) = (c2231 a b) := tc_sym (p28841 a b)
theorem p28843 : (c2690 a b) = (c3626 a b) := tc_sym (p28833 a b)
theorem p28844 : (c2691 a b) = (c3625 a b) := tc_col a b (p28843 a b) (p8920 a b) (p11772 a b)
theorem p28845 : (c3625 a b) = (c2691 a b) := tc_sym (p28844 a b)
theorem p28846 : (c2690 a b) = (c3626 a b) := tc_sym (p28833 a b)
theorem p28847 : (c2690 a b) * TCGen.eval a b TCGen.B = (c2966 a b) := tc_cong a b (p28846 a b) (p28564 a b) rfl
theorem p28848 : (c2966 a b) * TCGen.eval a b TCGen.b = (c2690 a b) := tc_inv a b (p28847 a b)
theorem p28849 : (c726 a b) = (c6759 a b) := tc_sym (p28836 a b)
theorem p28850 : (c725 a b) = (c6758 a b) := tc_col a b (p28849 a b) (p2150 a b) (p27263 a b)
theorem p28851 : (c6758 a b) = (c725 a b) := tc_sym (p28850 a b)
theorem p28852 : (c2231 a b) = (c2443 a b) := tc_sym (p28842 a b)
theorem p28853 : (c2232 a b) = (c2159 a b) := tc_col a b (p28852 a b) (p7075 a b) (p7992 a b)
theorem p28854 : (c2159 a b) = (c2232 a b) := tc_sym (p28853 a b)
theorem p28855 : (c2232 a b) = (c2159 a b) := tc_sym (p28854 a b)
theorem p28856 : (c2231 a b) = (c2443 a b) := tc_sym (p28842 a b)
theorem p28857 : (c2231 a b) * TCGen.eval a b TCGen.B = (c6526 a b) := tc_cong a b (p28856 a b) (p26196 a b) rfl
theorem p28858 : (c6526 a b) * TCGen.eval a b TCGen.b = (c2231 a b) := tc_inv a b (p28857 a b)
theorem p28859 : (c2691 a b) = (c3625 a b) := tc_sym (p28845 a b)
theorem p28860 : (c5907 a b) = (c6302 a b) := tc_col a b (p28859 a b) (p23693 a b) (p27429 a b)
theorem p28861 : (c6302 a b) = (c5907 a b) := tc_sym (p28860 a b)
theorem p28862 : (c2691 a b) = (c3625 a b) := tc_sym (p28845 a b)
theorem p28863 : (c3357 a b) = (c3624 a b) := tc_col a b (p28862 a b) (p28482 a b) (p11770 a b)
theorem p28864 : (c3624 a b) = (c3357 a b) := tc_sym (p28863 a b)
theorem p28865 : (c725 a b) = (c6758 a b) := tc_sym (p28851 a b)
theorem p28866 : (c3201 a b) = (c6757 a b) := tc_col a b (p28865 a b) (p21322 a b) (p27261 a b)
theorem p28867 : (c6757 a b) = (c3201 a b) := tc_sym (p28866 a b)
theorem p28868 : (c2159 a b) = (c2232 a b) := tc_sym (p28855 a b)
theorem p28869 : (c2159 a b) * TCGen.eval a b TCGen.A = (c2231 a b) := tc_cong a b (p28868 a b) (p7076 a b) rfl
theorem p28870 : (c2231 a b) * TCGen.eval a b TCGen.a = (c2159 a b) := tc_inv a b (p28869 a b)
theorem p28871 : (c2159 a b) = (c2232 a b) := tc_sym (p28855 a b)
theorem p28872 : (c2012 a b) = (c2233 a b) := tc_col a b (p28871 a b) (p6835 a b) (p7077 a b)
theorem p28873 : (c2233 a b) = (c2012 a b) := tc_sym (p28872 a b)
theorem p28877 : (c5907 a b) = (c6302 a b) := tc_sym (p28861 a b)
theorem p28878 : (c5883 a b) = (c6283 a b) := tc_col a b (p28877 a b) (p23691 a b) (p25499 a b)
theorem p28879 : (c6283 a b) = (c5883 a b) := tc_sym (p28878 a b)
theorem p28880 : (c5907 a b) = (c6302 a b) := tc_sym (p28861 a b)
theorem p28881 : (c5907 a b) * TCGen.eval a b TCGen.b = (c2999 a b) := tc_cong a b (p28880 a b) (p24995 a b) rfl
theorem p28883 : (c3357 a b) = (c3624 a b) := tc_sym (p28864 a b)
theorem p28884 : (c3357 a b) * TCGen.eval a b TCGen.A = (c3623 a b) := tc_cong a b (p28883 a b) (p11768 a b) rfl
theorem p28885 : (c3623 a b) * TCGen.eval a b TCGen.a = (c3357 a b) := tc_inv a b (p28884 a b)
theorem p28886 : (c3201 a b) = (c6757 a b) := tc_sym (p28867 a b)
theorem p28887 : (c2138 a b) = (c6756 a b) := tc_col a b (p28886 a b) (p26973 a b) (p27259 a b)
theorem p28888 : (c6756 a b) = (c2138 a b) := tc_sym (p28887 a b)
theorem p28889 : (c2012 a b) = (c2233 a b) := tc_sym (p28873 a b)
theorem p28890 : (c2221 a b) = (c2184 a b) := tc_col a b (p28889 a b) (p6994 a b) (p7079 a b)
theorem p28891 : (c2184 a b) = (c2221 a b) := tc_sym (p28890 a b)
theorem p28892 : (c2221 a b) = (c2184 a b) := tc_sym (p28891 a b)
theorem p28893 : (c2012 a b) = (c2233 a b) := tc_sym (p28873 a b)
theorem p28894 : (c2013 a b) = (c6655 a b) := tc_col a b (p28893 a b) (p6350 a b) (p26816 a b)
theorem p28895 : (c6655 a b) = (c2013 a b) := tc_sym (p28894 a b)
theorem p28896 : (c5883 a b) = (c6283 a b) := tc_sym (p28879 a b)
theorem p28897 : (c5882 a b) = (c6282 a b) := tc_col a b (p28896 a b) (p23493 a b) (p24891 a b)
theorem p28898 : (c6282 a b) = (c5882 a b) := tc_sym (p28897 a b)
theorem p28902 : (c5883 a b) = (c6283 a b) := tc_sym (p28879 a b)
theorem p28903 : (c5883 a b) * TCGen.eval a b TCGen.B = (c1262 a b) := tc_cong a b (p28902 a b) (p25504 a b) rfl
theorem p28905 : (c2138 a b) = (c6756 a b) := tc_sym (p28888 a b)
theorem p28906 : (c3203 a b) = (c6755 a b) := tc_col a b (p28905 a b) (p26991 a b) (p27257 a b)
theorem p28907 : (c6755 a b) = (c3203 a b) := tc_sym (p28906 a b)
theorem p28908 : (c2184 a b) = (c2221 a b) := tc_sym (p28892 a b)
theorem p28909 : (c2184 a b) * TCGen.eval a b TCGen.A = (c2012 a b) := tc_cong a b (p28908 a b) (p6995 a b) rfl
theorem p28910 : (c2012 a b) * TCGen.eval a b TCGen.a = (c2184 a b) := tc_inv a b (p28909 a b)
theorem p28911 : (c2184 a b) = (c2221 a b) := tc_sym (p28892 a b)
theorem p28912 : (c6732 a b) = (c5076 a b) := tc_col a b (p28911 a b) (p27140 a b) (p17320 a b)
theorem p28913 : (c5076 a b) = (c6732 a b) := tc_sym (p28912 a b)
theorem p28914 : (c6732 a b) = (c5076 a b) := tc_sym (p28913 a b)
theorem p28915 : (c2184 a b) = (c2221 a b) := tc_sym (p28892 a b)
theorem p28916 : (c6763 a b) = (c5082 a b) := tc_col a b (p28915 a b) (p27279 a b) (p17334 a b)
theorem p28917 : (c5082 a b) = (c6763 a b) := tc_sym (p28916 a b)
theorem p28918 : (c6763 a b) = (c5082 a b) := tc_sym (p28917 a b)
theorem p28919 : (c2013 a b) = (c6655 a b) := tc_sym (p28895 a b)
theorem p28920 : (c6544 a b) = (c6654 a b) := tc_col a b (p28919 a b) (p26248 a b) (p26602 a b)
theorem p28921 : (c6654 a b) = (c6544 a b) := tc_sym (p28920 a b)
theorem p28922 : (c5882 a b) = (c6282 a b) := tc_sym (p28898 a b)
theorem p28923 : (c5882 a b) * TCGen.eval a b TCGen.A = (c6281 a b) := tc_cong a b (p28922 a b) (p24889 a b) rfl
theorem p28925 : (c3203 a b) = (c6755 a b) := tc_sym (p28907 a b)
theorem p28926 : (c3203 a b) * TCGen.eval a b TCGen.B = (c6754 a b) := tc_cong a b (p28925 a b) (p27255 a b) rfl
theorem p28927 : (c6754 a b) * TCGen.eval a b TCGen.b = (c3203 a b) := tc_inv a b (p28926 a b)
theorem p28928 : (c5076 a b) = (c6732 a b) := tc_sym (p28914 a b)
theorem p28929 : (c5076 a b) * TCGen.eval a b TCGen.A = (c6731 a b) := tc_cong a b (p28928 a b) (p27138 a b) rfl
theorem p28930 : (c6731 a b) * TCGen.eval a b TCGen.a = (c5076 a b) := tc_inv a b (p28929 a b)
theorem p28931 : (c5076 a b) = (c6732 a b) := tc_sym (p28914 a b)
theorem p28932 : (c5077 a b) = (c6764 a b) := tc_col a b (p28931 a b) (p17322 a b) (p27283 a b)
theorem p28933 : (c6764 a b) = (c5077 a b) := tc_sym (p28932 a b)
theorem p28934 : (c5076 a b) = (c6732 a b) := tc_sym (p28914 a b)
theorem p28935 : (c5076 a b) * TCGen.eval a b TCGen.B = (c2184 a b) := tc_cong a b (p28934 a b) (p27139 a b) rfl
theorem p28936 : (c2184 a b) * TCGen.eval a b TCGen.b = (c5076 a b) := tc_inv a b (p28935 a b)
theorem p28937 : (c5082 a b) = (c6763 a b) := tc_sym (p28918 a b)
theorem p28938 : (c5082 a b) * TCGen.eval a b TCGen.b = (c2184 a b) := tc_cong a b (p28937 a b) (p27278 a b) rfl
theorem p28939 : (c2184 a b) * TCGen.eval a b TCGen.B = (c5082 a b) := tc_inv a b (p28938 a b)
theorem p28940 : (c5082 a b) = (c6763 a b) := tc_sym (p28918 a b)
theorem p28941 : (c5083 a b) = (c6018 a b) := tc_col a b (p28940 a b) (p17336 a b) (p27277 a b)
theorem p28942 : (c6018 a b) = (c5083 a b) := tc_sym (p28941 a b)
theorem p28943 : (c6544 a b) = (c6654 a b) := tc_sym (p28921 a b)
theorem p28944 : (c6607 a b) = (c6467 a b) := tc_col a b (p28943 a b) (p26461 a b) (p26600 a b)
theorem p28945 : (c6467 a b) = (c6607 a b) := tc_sym (p28944 a b)
theorem p28946 : (c6607 a b) = (c6467 a b) := tc_sym (p28945 a b)
theorem p28947 : (c5077 a b) = (c6764 a b) := tc_sym (p28933 a b)
theorem p28948 : (c5077 a b) * TCGen.eval a b TCGen.A = (c6015 a b) := tc_cong a b (p28947 a b) (p27281 a b) rfl
theorem p28949 : (c6015 a b) * TCGen.eval a b TCGen.a = (c5077 a b) := tc_inv a b (p28948 a b)
theorem p28950 : (c5083 a b) = (c6018 a b) := tc_sym (p28942 a b)
theorem p28951 : (c2819 a b) = (c6328 a b) := tc_col a b (p28950 a b) (p18094 a b) (p25081 a b)
theorem p28952 : (c6328 a b) = (c2819 a b) := tc_sym (p28951 a b)
theorem p28953 : (c5083 a b) = (c6018 a b) := tc_sym (p28942 a b)
theorem p28954 : (c5083 a b) * TCGen.eval a b TCGen.A = (c5941 a b) := tc_cong a b (p28953 a b) (p24114 a b) rfl
theorem p28955 : (c5941 a b) * TCGen.eval a b TCGen.a = (c5083 a b) := tc_inv a b (p28954 a b)
theorem p28956 : (c6467 a b) = (c6607 a b) := tc_sym (p28946 a b)
theorem p28957 : (c6467 a b) * TCGen.eval a b TCGen.a = (c6544 a b) := tc_cong a b (p28956 a b) (p26460 a b) rfl
theorem p28959 : (c6467 a b) = (c6607 a b) := tc_sym (p28946 a b)
theorem p28960 : (c6470 a b) = (c6606 a b) := tc_col a b (p28959 a b) (p26031 a b) (p26459 a b)
theorem p28961 : (c6606 a b) = (c6470 a b) := tc_sym (p28960 a b)
theorem p28962 : (c2819 a b) = (c6328 a b) := tc_sym (p28952 a b)
theorem p28963 : (c2818 a b) = (c6329 a b) := tc_col a b (p28962 a b) (p9289 a b) (p25083 a b)
theorem p28964 : (c6329 a b) = (c2818 a b) := tc_sym (p28963 a b)
theorem p28965 : (c6470 a b) = (c6606 a b) := tc_sym (p28961 a b)
theorem p28966 : (c6636 a b) = (c6605 a b) := tc_col a b (p28965 a b) (p26539 a b) (p26457 a b)
theorem p28967 : (c6605 a b) = (c6636 a b) := tc_sym (p28966 a b)
theorem p28968 : (c6636 a b) = (c6605 a b) := tc_sym (p28967 a b)
theorem p28969 : (c2818 a b) = (c6329 a b) := tc_sym (p28964 a b)
theorem p28970 : (c2688 a b) = (c6330 a b) := tc_col a b (p28969 a b) (p9287 a b) (p25085 a b)
theorem p28971 : (c6330 a b) = (c2688 a b) := tc_sym (p28970 a b)
theorem p28972 : (c6605 a b) = (c6636 a b) := tc_sym (p28968 a b)
theorem p28973 : (c6605 a b) * TCGen.eval a b TCGen.a = (c6470 a b) := tc_cong a b (p28972 a b) (p26538 a b) rfl
theorem p28975 : (c6605 a b) = (c6636 a b) := tc_sym (p28968 a b)
theorem p28976 : (c6605 a b) * TCGen.eval a b TCGen.B = (c6635 a b) := tc_cong a b (p28975 a b) (p26537 a b) rfl
theorem p28978 : (c2688 a b) = (c6330 a b) := tc_sym (p28971 a b)
theorem p28979 : (c1829 a b) = (c2737 a b) := tc_col a b (p28978 a b) (p18027 a b) (p25087 a b)
theorem p28980 : (c2737 a b) = (c1829 a b) := tc_sym (p28979 a b)
theorem p28981 : (c1829 a b) = (c2737 a b) := tc_sym (p28980 a b)
theorem p28982 : (c2704 a b) = (c2650 a b) := tc_col a b (p28981 a b) (p23795 a b) (p9069 a b)
theorem p28983 : (c2650 a b) = (c2704 a b) := tc_sym (p28982 a b)
theorem p28984 : (c2704 a b) = (c2650 a b) := tc_sym (p28983 a b)
theorem p28985 : (c1829 a b) = (c2737 a b) := tc_sym (p28980 a b)
theorem p28986 : (c1828 a b) = (c2736 a b) := tc_col a b (p28985 a b) (p5700 a b) (p9068 a b)
theorem p28987 : (c2736 a b) = (c1828 a b) := tc_sym (p28986 a b)
theorem p28988 : (c2650 a b) = (c2704 a b) := tc_sym (p28984 a b)
theorem p28989 : (c2650 a b) * TCGen.eval a b TCGen.A = (c1829 a b) := tc_cong a b (p28988 a b) (p23796 a b) rfl
theorem p28990 : (c1829 a b) * TCGen.eval a b TCGen.a = (c2650 a b) := tc_inv a b (p28989 a b)
theorem p28991 : (c2650 a b) = (c2704 a b) := tc_sym (p28984 a b)
theorem p28992 : (c290 a b) = (c2705 a b) := tc_col a b (p28991 a b) (p8796 a b) (p8983 a b)
theorem p28993 : (c2705 a b) = (c290 a b) := tc_sym (p28992 a b)
theorem p28994 : (c1828 a b) = (c2736 a b) := tc_sym (p28987 a b)
theorem p28995 : (c1828 a b) * TCGen.eval a b TCGen.a = (c2735 a b) := tc_cong a b (p28994 a b) (p9066 a b) rfl
theorem p28996 : (c2735 a b) * TCGen.eval a b TCGen.A = (c1828 a b) := tc_inv a b (p28995 a b)
theorem p28997 : (c290 a b) = (c2705 a b) := tc_sym (p28993 a b)
theorem p28998 : (c2687 a b) = (c2664 a b) := tc_col a b (p28997 a b) (p8909 a b) (p8985 a b)
theorem p28999 : (c2664 a b) = (c2687 a b) := tc_sym (p28998 a b)
theorem p29000 : (c2687 a b) = (c2664 a b) := tc_sym (p28999 a b)
theorem p29001 : (c2664 a b) = (c2687 a b) := tc_sym (p29000 a b)
theorem p29002 : (c389 a b) = (c2765 a b) := tc_col a b (p29001 a b) (p8849 a b) (p9143 a b)
theorem p29003 : (c2765 a b) = (c389 a b) := tc_sym (p29002 a b)
theorem p29004 : (c2664 a b) = (c2687 a b) := tc_sym (p29000 a b)
theorem p29005 : (c2664 a b) * TCGen.eval a b TCGen.A = (c290 a b) := tc_cong a b (p29004 a b) (p8910 a b) rfl
theorem p29006 : (c290 a b) * TCGen.eval a b TCGen.a = (c2664 a b) := tc_inv a b (p29005 a b)
theorem p29007 : (c2664 a b) = (c2687 a b) := tc_sym (p29000 a b)
theorem p29008 : (c4607 a b) = (c5011 a b) := tc_col a b (p29007 a b) (p20020 a b) (p17090 a b)
theorem p29009 : (c5011 a b) = (c4607 a b) := tc_sym (p29008 a b)
theorem p29010 : (c2664 a b) = (c2687 a b) := tc_sym (p29000 a b)
theorem p29011 : (c2541 a b) = (c2793 a b) := tc_col a b (p29010 a b) (p18384 a b) (p9224 a b)
theorem p29012 : (c2793 a b) = (c2541 a b) := tc_sym (p29011 a b)
theorem p29013 : (c389 a b) = (c2765 a b) := tc_sym (p29003 a b)
theorem p29014 : (c1088 a b) = (c2766 a b) := tc_col a b (p29013 a b) (p8851 a b) (p9145 a b)
theorem p29015 : (c2766 a b) = (c1088 a b) := tc_sym (p29014 a b)
theorem p29016 : (c4607 a b) = (c5011 a b) := tc_sym (p29009 a b)
theorem p29017 : (c5205 a b) = (c5010 a b) := tc_col a b (p29016 a b) (p20016 a b) (p17088 a b)
theorem p29018 : (c5010 a b) = (c5205 a b) := tc_sym (p29017 a b)
theorem p29019 : (c5205 a b) = (c5010 a b) := tc_sym (p29018 a b)
theorem p29020 : (c2541 a b) = (c2793 a b) := tc_sym (p29012 a b)
theorem p29021 : (c2977 a b) = (c1542 a b) := tc_col a b (p29020 a b) (p18377 a b) (p9226 a b)
theorem p29022 : (c1542 a b) = (c2977 a b) := tc_sym (p29021 a b)
theorem p29023 : (c2977 a b) = (c1542 a b) := tc_sym (p29022 a b)
theorem p29024 : (c2541 a b) = (c2793 a b) := tc_sym (p29012 a b)
theorem p29025 : (c525 a b) = (c2963 a b) := tc_col a b (p29024 a b) (p18380 a b) (p9707 a b)
theorem p29026 : (c2963 a b) = (c525 a b) := tc_sym (p29025 a b)
theorem p29027 : (c2541 a b) = (c2793 a b) := tc_sym (p29012 a b)
theorem p29028 : (c2540 a b) = (c5006 a b) := tc_col a b (p29027 a b) (p8341 a b) (p17077 a b)
theorem p29029 : (c5006 a b) = (c2540 a b) := tc_sym (p29028 a b)
theorem p29030 : (c1088 a b) = (c2766 a b) := tc_sym (p29015 a b)
theorem p29031 : (c2364 a b) = (c2767 a b) := tc_col a b (p29030 a b) (p18083 a b) (p9147 a b)
theorem p29032 : (c2767 a b) = (c2364 a b) := tc_sym (p29031 a b)
theorem p29033 : (c5010 a b) = (c5205 a b) := tc_sym (p29019 a b)
theorem p29034 : (c5010 a b) * TCGen.eval a b TCGen.a = (c4607 a b) := tc_cong a b (p29033 a b) (p20017 a b) rfl
theorem p29035 : (c4607 a b) * TCGen.eval a b TCGen.A = (c5010 a b) := tc_inv a b (p29034 a b)
theorem p29036 : (c5010 a b) = (c5205 a b) := tc_sym (p29019 a b)
theorem p29037 : (c5010 a b) * TCGen.eval a b TCGen.B = (c5204 a b) := tc_cong a b (p29036 a b) (p18809 a b) rfl
theorem p29039 : (c1542 a b) = (c2977 a b) := tc_sym (p29023 a b)
theorem p29040 : (c1542 a b) * TCGen.eval a b TCGen.A = (c2541 a b) := tc_cong a b (p29039 a b) (p18378 a b) rfl
theorem p29041 : (c2541 a b) * TCGen.eval a b TCGen.a = (c1542 a b) := tc_inv a b (p29040 a b)
theorem p29042 : (c1542 a b) = (c2977 a b) := tc_sym (p29023 a b)
theorem p29043 : (c1075 a b) = (c2978 a b) := tc_col a b (p29042 a b) (p9564 a b) (p9777 a b)
theorem p29044 : (c2978 a b) = (c1075 a b) := tc_sym (p29043 a b)
theorem p29045 : (c525 a b) = (c2963 a b) := tc_sym (p29026 a b)
theorem p29046 : (c2850 a b) = (c2962 a b) := tc_col a b (p29045 a b) (p9392 a b) (p9705 a b)
theorem p29047 : (c2962 a b) = (c2850 a b) := tc_sym (p29046 a b)
theorem p29048 : (c2540 a b) = (c5006 a b) := tc_sym (p29029 a b)
theorem p29049 : (c4607 a b) = (c5005 a b) := tc_col a b (p29048 a b) (p23577 a b) (p17075 a b)
theorem p29050 : (c5005 a b) = (c4607 a b) := tc_sym (p29049 a b)
theorem p29051 : (c2364 a b) = (c2767 a b) := tc_sym (p29032 a b)
theorem p29052 : (c5134 a b) = (c2347 a b) := tc_col a b (p29051 a b) (p17961 a b) (p18112 a b)
theorem p29053 : (c2347 a b) = (c5134 a b) := tc_sym (p29052 a b)
theorem p29054 : (c5134 a b) = (c2347 a b) := tc_sym (p29053 a b)
theorem p29055 : (c2364 a b) = (c2767 a b) := tc_sym (p29032 a b)
theorem p29056 : (c2365 a b) = (c5530 a b) := tc_col a b (p29055 a b) (p7594 a b) (p21612 a b)
theorem p29057 : (c5530 a b) = (c2365 a b) := tc_sym (p29056 a b)
theorem p29058 : (c1075 a b) = (c2978 a b) := tc_sym (p29044 a b)
theorem p29059 : (c1059 a b) = (c2979 a b) := tc_col a b (p29058 a b) (p20596 a b) (p9779 a b)
theorem p29060 : (c2979 a b) = (c1059 a b) := tc_sym (p29059 a b)
theorem p29061 : (c2850 a b) = (c2962 a b) := tc_sym (p29047 a b)
theorem p29062 : (c2851 a b) = (c2961 a b) := tc_col a b (p29061 a b) (p9394 a b) (p9703 a b)
theorem p29063 : (c2961 a b) = (c2851 a b) := tc_sym (p29062 a b)
theorem p29064 : (c4607 a b) = (c5005 a b) := tc_sym (p29050 a b)
theorem p29065 : (c5010 a b) = (c5004 a b) := tc_col a b (p29064 a b) (p29035 a b) (p17073 a b)
theorem p29066 : (c5004 a b) = (c5010 a b) := tc_sym (p29065 a b)
theorem p29067 : (c5010 a b) = (c5004 a b) := tc_sym (p29066 a b)
theorem p29068 : (c2347 a b) = (c5134 a b) := tc_sym (p29054 a b)
theorem p29069 : (c2347 a b) * TCGen.eval a b TCGen.A = (c2364 a b) := tc_cong a b (p29068 a b) (p17962 a b) rfl
theorem p29070 : (c2364 a b) * TCGen.eval a b TCGen.a = (c2347 a b) := tc_inv a b (p29069 a b)
theorem p29071 : (c2347 a b) = (c5134 a b) := tc_sym (p29054 a b)
theorem p29072 : (c5499 a b) = (c5135 a b) := tc_col a b (p29071 a b) (p21534 a b) (p17963 a b)
theorem p29073 : (c5135 a b) = (c5499 a b) := tc_sym (p29072 a b)
theorem p29074 : (c5499 a b) = (c5135 a b) := tc_sym (p29073 a b)
theorem p29075 : (c2347 a b) = (c5134 a b) := tc_sym (p29054 a b)
theorem p29076 : (c3472 a b) = (c5139 a b) := tc_col a b (p29075 a b) (p18114 a b) (p18128 a b)
theorem p29077 : (c5139 a b) = (c3472 a b) := tc_sym (p29076 a b)
theorem p29078 : (c2365 a b) = (c5530 a b) := tc_sym (p29057 a b)
theorem p29079 : (c2366 a b) = (c5529 a b) := tc_col a b (p29078 a b) (p7596 a b) (p21610 a b)
theorem p29080 : (c5529 a b) = (c2366 a b) := tc_sym (p29079 a b)
theorem p29081 : (c1059 a b) = (c2979 a b) := tc_sym (p29060 a b)
theorem p29082 : (c1058 a b) = (c2980 a b) := tc_col a b (p29081 a b) (p3138 a b) (p9781 a b)
theorem p29083 : (c2980 a b) = (c1058 a b) := tc_sym (p29082 a b)
theorem p29084 : (c2851 a b) = (c2961 a b) := tc_sym (p29063 a b)
theorem p29085 : (c2851 a b) * TCGen.eval a b TCGen.A = (c2944 a b) := tc_cong a b (p29084 a b) (p20891 a b) rfl
theorem p29086 : (c2944 a b) * TCGen.eval a b TCGen.a = (c2851 a b) := tc_inv a b (p29085 a b)
theorem p29087 : (c5004 a b) = (c5010 a b) := tc_sym (p29067 a b)
theorem p29088 : (c5004 a b) * TCGen.eval a b TCGen.a = (c4607 a b) := tc_cong a b (p29087 a b) (p29034 a b) rfl
theorem p29089 : (c4607 a b) * TCGen.eval a b TCGen.A = (c5004 a b) := tc_inv a b (p29088 a b)
theorem p29090 : (c5004 a b) = (c5010 a b) := tc_sym (p29067 a b)
theorem p29091 : (c5003 a b) = (c5009 a b) := tc_col a b (p29090 a b) (p17071 a b) (p17086 a b)
theorem p29092 : (c5009 a b) = (c5003 a b) := tc_sym (p29091 a b)
theorem p29093 : (c5004 a b) = (c5010 a b) := tc_sym (p29067 a b)
theorem p29094 : (c5004 a b) * TCGen.eval a b TCGen.b = (c6002 a b) := tc_cong a b (p29093 a b) (p24073 a b) rfl
theorem p29096 : (c5004 a b) = (c5010 a b) := tc_sym (p29067 a b)
theorem p29097 : (c5004 a b) * TCGen.eval a b TCGen.B = (c5204 a b) := tc_cong a b (p29096 a b) (p29037 a b) rfl
theorem p29098 : (c5204 a b) * TCGen.eval a b TCGen.b = (c5004 a b) := tc_inv a b (p29097 a b)
theorem p29099 : (c5135 a b) = (c5499 a b) := tc_sym (p29074 a b)
theorem p29100 : (c5553 a b) = (c5507 a b) := tc_col a b (p29099 a b) (p21725 a b) (p21553 a b)
theorem p29101 : (c5507 a b) = (c5553 a b) := tc_sym (p29100 a b)
theorem p29102 : (c5553 a b) = (c5507 a b) := tc_sym (p29101 a b)
theorem p29103 : (c5135 a b) = (c5499 a b) := tc_sym (p29074 a b)
theorem p29104 : (c5135 a b) * TCGen.eval a b TCGen.A = (c961 a b) := tc_cong a b (p29103 a b) (p21532 a b) rfl
theorem p29105 : (c961 a b) * TCGen.eval a b TCGen.a = (c5135 a b) := tc_inv a b (p29104 a b)
theorem p29106 : (c5135 a b) = (c5499 a b) := tc_sym (p29074 a b)
theorem p29107 : (c5136 a b) = (c5547 a b) := tc_col a b (p29106 a b) (p17965 a b) (p21704 a b)
theorem p29108 : (c5547 a b) = (c5136 a b) := tc_sym (p29107 a b)
theorem p29109 : (c5135 a b) = (c5499 a b) := tc_sym (p29074 a b)
theorem p29110 : (c5135 a b) * TCGen.eval a b TCGen.B = (c2347 a b) := tc_cong a b (p29109 a b) (p21533 a b) rfl
theorem p29111 : (c2347 a b) * TCGen.eval a b TCGen.b = (c5135 a b) := tc_inv a b (p29110 a b)
theorem p29112 : (c3472 a b) = (c5139 a b) := tc_sym (p29077 a b)
theorem p29113 : (c5547 a b) = (c5140 a b) := tc_col a b (p29112 a b) (p21707 a b) (p18130 a b)
theorem p29114 : (c5136 a b) = (c5547 a b) := tc_sym (p29108 a b)
theorem p29115 : (c5136 a b) = (c5140 a b) := tc_trans (p29114 a b) (p29113 a b)
theorem p29116 : (c5140 a b) = (c5136 a b) := tc_sym (p29115 a b)
theorem p29117 : (c2366 a b) = (c5529 a b) := tc_sym (p29080 a b)
theorem p29118 : (c2366 a b) * TCGen.eval a b TCGen.A = (c5528 a b) := tc_cong a b (p29117 a b) (p21608 a b) rfl
theorem p29120 : (c1058 a b) = (c2980 a b) := tc_sym (p29083 a b)
theorem p29121 : (c546 a b) = (c2981 a b) := tc_col a b (p29120 a b) (p3157 a b) (p9783 a b)
theorem p29122 : (c2981 a b) = (c546 a b) := tc_sym (p29121 a b)
theorem p29123 : (c5003 a b) = (c5009 a b) := tc_sym (p29092 a b)
theorem p29124 : (c5003 a b) * TCGen.eval a b TCGen.b = (c5008 a b) := tc_cong a b (p29123 a b) (p17084 a b) rfl
theorem p29126 : (c5507 a b) = (c5553 a b) := tc_sym (p29102 a b)
theorem p29127 : (c5507 a b) * TCGen.eval a b TCGen.a = (c5554 a b) := tc_cong a b (p29126 a b) (p21727 a b) rfl
theorem p29128 : (c5554 a b) * TCGen.eval a b TCGen.A = (c5507 a b) := tc_inv a b (p29127 a b)
theorem p29129 : (c5507 a b) = (c5553 a b) := tc_sym (p29102 a b)
theorem p29130 : (c5507 a b) * TCGen.eval a b TCGen.A = (c5135 a b) := tc_cong a b (p29129 a b) (p21726 a b) rfl
theorem p29131 : (c5135 a b) * TCGen.eval a b TCGen.a = (c5507 a b) := tc_inv a b (p29130 a b)
theorem p29132 : (c5136 a b) = (c5547 a b) := tc_sym (p29108 a b)
theorem p29133 : (c5136 a b) * TCGen.eval a b TCGen.b = (c3472 a b) := tc_cong a b (p29132 a b) (p21706 a b) rfl
theorem p29134 : (c3472 a b) * TCGen.eval a b TCGen.B = (c5136 a b) := tc_inv a b (p29133 a b)
theorem p29135 : (c5136 a b) = (c5140 a b) := tc_sym (p29116 a b)
theorem p29136 : (c5137 a b) = (c5141 a b) := tc_col a b (p29135 a b) (p17967 a b) (p18132 a b)
theorem p29137 : (c5141 a b) = (c5137 a b) := tc_sym (p29136 a b)
theorem p29138 : (c546 a b) = (c2981 a b) := tc_sym (p29122 a b)
theorem p29139 : (c543 a b) = (c2982 a b) := tc_col a b (p29138 a b) (p1600 a b) (p9785 a b)
theorem p29140 : (c2982 a b) = (c543 a b) := tc_sym (p29139 a b)
theorem p29141 : (c5137 a b) = (c5141 a b) := tc_sym (p29137 a b)
theorem p29142 : (c5138 a b) = (c5142 a b) := tc_col a b (p29141 a b) (p17969 a b) (p18134 a b)
theorem p29143 : (c5142 a b) = (c5138 a b) := tc_sym (p29142 a b)
theorem p29144 : (c543 a b) = (c2982 a b) := tc_sym (p29140 a b)
theorem p29145 : (c875 a b) = (c2570 a b) := tc_col a b (p29144 a b) (p2559 a b) (p9787 a b)
theorem p29146 : (c2570 a b) = (c875 a b) := tc_sym (p29145 a b)
theorem p29147 : (c5138 a b) = (c5142 a b) := tc_sym (p29143 a b)
theorem p29148 : (c5593 a b) = (c711 a b) := tc_col a b (p29147 a b) (p21847 a b) (p18136 a b)
theorem p29149 : (c711 a b) = (c5593 a b) := tc_sym (p29148 a b)
theorem p29150 : (c5593 a b) = (c711 a b) := tc_sym (p29149 a b)
theorem p29151 : (c875 a b) = (c2570 a b) := tc_sym (p29146 a b)
theorem p29152 : (c2844 a b) = (c542 a b) := tc_col a b (p29151 a b) (p9378 a b) (p8416 a b)
theorem p29153 : (c542 a b) = (c2844 a b) := tc_sym (p29152 a b)
theorem p29154 : (c2844 a b) = (c542 a b) := tc_sym (p29153 a b)
theorem p29155 : (c875 a b) = (c2570 a b) := tc_sym (p29146 a b)
theorem p29156 : (c876 a b) = (c2575 a b) := tc_col a b (p29155 a b) (p2561 a b) (p8429 a b)
theorem p29157 : (c2575 a b) = (c876 a b) := tc_sym (p29156 a b)
theorem p29158 : (c875 a b) = (c2570 a b) := tc_sym (p29146 a b)
theorem p29159 : (c880 a b) = (c2569 a b) := tc_col a b (p29158 a b) (p2571 a b) (p8415 a b)
theorem p29160 : (c2569 a b) = (c880 a b) := tc_sym (p29159 a b)
theorem p29161 : (c711 a b) = (c5593 a b) := tc_sym (p29150 a b)
theorem p29162 : (c3064 a b) = (c5594 a b) := tc_col a b (p29161 a b) (p21783 a b) (p21849 a b)
theorem p29163 : (c5594 a b) = (c3064 a b) := tc_sym (p29162 a b)
theorem p29164 : (c711 a b) = (c5593 a b) := tc_sym (p29150 a b)
theorem p29165 : (c711 a b) * TCGen.eval a b TCGen.b = (c5138 a b) := tc_cong a b (p29164 a b) (p21848 a b) rfl
theorem p29166 : (c5138 a b) * TCGen.eval a b TCGen.B = (c711 a b) := tc_inv a b (p29165 a b)
theorem p29167 : (c542 a b) = (c2844 a b) := tc_sym (p29154 a b)
theorem p29168 : (c542 a b) * TCGen.eval a b TCGen.A = (c875 a b) := tc_cong a b (p29167 a b) (p9379 a b) rfl
theorem p29169 : (c875 a b) * TCGen.eval a b TCGen.a = (c542 a b) := tc_inv a b (p29168 a b)
theorem p29170 : (c542 a b) = (c2844 a b) := tc_sym (p29154 a b)
theorem p29171 : (c2303 a b) = (c2845 a b) := tc_col a b (p29170 a b) (p7301 a b) (p9380 a b)
theorem p29172 : (c2845 a b) = (c2303 a b) := tc_sym (p29171 a b)
theorem p29173 : (c876 a b) = (c2575 a b) := tc_sym (p29157 a b)
theorem p29174 : (c877 a b) = (c2574 a b) := tc_col a b (p29173 a b) (p2563 a b) (p8427 a b)
theorem p29175 : (c2574 a b) = (c877 a b) := tc_sym (p29174 a b)
theorem p29176 : (c880 a b) = (c2569 a b) := tc_sym (p29160 a b)
theorem p29177 : (c880 a b) * TCGen.eval a b TCGen.A = (c2976 a b) := tc_cong a b (p29176 a b) (p9757 a b) rfl
theorem p29178 : (c2976 a b) * TCGen.eval a b TCGen.a = (c880 a b) := tc_inv a b (p29177 a b)
theorem p29179 : (c880 a b) = (c2569 a b) := tc_sym (p29160 a b)
theorem p29180 : (c881 a b) = (c2568 a b) := tc_col a b (p29179 a b) (p2573 a b) (p8413 a b)
theorem p29181 : (c2568 a b) = (c881 a b) := tc_sym (p29180 a b)
theorem p29182 : (c3064 a b) = (c5594 a b) := tc_sym (p29163 a b)
theorem p29183 : (c3063 a b) = (c3067 a b) := tc_col a b (p29182 a b) (p10031 a b) (p21851 a b)
theorem p29184 : (c3067 a b) = (c3063 a b) := tc_sym (p29183 a b)
theorem p29185 : (c2303 a b) = (c2845 a b) := tc_sym (p29172 a b)
theorem p29186 : (c2997 a b) = (c2846 a b) := tc_col a b (p29185 a b) (p9825 a b) (p9382 a b)
theorem p29187 : (c2846 a b) = (c2997 a b) := tc_sym (p29186 a b)
theorem p29188 : (c2997 a b) = (c2846 a b) := tc_sym (p29187 a b)
theorem p29189 : (c877 a b) = (c2574 a b) := tc_sym (p29175 a b)
theorem p29190 : (c877 a b) * TCGen.eval a b TCGen.A = (c2573 a b) := tc_cong a b (p29189 a b) (p8425 a b) rfl
theorem p29191 : (c2573 a b) * TCGen.eval a b TCGen.a = (c877 a b) := tc_inv a b (p29190 a b)
theorem p29192 : (c881 a b) = (c2568 a b) := tc_sym (p29181 a b)
theorem p29193 : (c881 a b) * TCGen.eval a b TCGen.A = (c2567 a b) := tc_cong a b (p29192 a b) (p8411 a b) rfl
theorem p29194 : (c2567 a b) * TCGen.eval a b TCGen.a = (c881 a b) := tc_inv a b (p29193 a b)
theorem p29195 : (c3063 a b) = (c3067 a b) := tc_sym (p29184 a b)
theorem p29196 : (c3062 a b) = (c3066 a b) := tc_col a b (p29195 a b) (p10029 a b) (p10039 a b)
theorem p29197 : (c3066 a b) = (c3062 a b) := tc_sym (p29196 a b)
theorem p29198 : (c3063 a b) = (c3067 a b) := tc_sym (p29184 a b)
theorem p29199 : (c3063 a b) * TCGen.eval a b TCGen.B = (c3068 a b) := tc_cong a b (p29198 a b) (p10040 a b) rfl
theorem p29200 : (c3068 a b) * TCGen.eval a b TCGen.b = (c3063 a b) := tc_inv a b (p29199 a b)
theorem p29201 : (c2846 a b) = (c2997 a b) := tc_sym (p29188 a b)
theorem p29202 : (c2846 a b) * TCGen.eval a b TCGen.A = (c2303 a b) := tc_cong a b (p29201 a b) (p9826 a b) rfl
theorem p29203 : (c2303 a b) * TCGen.eval a b TCGen.a = (c2846 a b) := tc_inv a b (p29202 a b)
theorem p29204 : (c3062 a b) = (c3066 a b) := tc_sym (p29197 a b)
theorem p29205 : (c3320 a b) = (c3065 a b) := tc_col a b (p29204 a b) (p10747 a b) (p10037 a b)
theorem p29206 : (c3065 a b) = (c3320 a b) := tc_sym (p29205 a b)
theorem p29207 : (c3320 a b) = (c3065 a b) := tc_sym (p29206 a b)
theorem p29208 : (c3065 a b) = (c3320 a b) := tc_sym (p29207 a b)
theorem p29209 : (c2489 a b) = (c3321 a b) := tc_col a b (p29208 a b) (p10605 a b) (p10749 a b)
theorem p29210 : (c3321 a b) = (c2489 a b) := tc_sym (p29209 a b)
theorem p29211 : (c3065 a b) = (c3320 a b) := tc_sym (p29207 a b)
theorem p29212 : (c3065 a b) * TCGen.eval a b TCGen.B = (c3062 a b) := tc_cong a b (p29211 a b) (p10748 a b) rfl
theorem p29213 : (c3062 a b) * TCGen.eval a b TCGen.b = (c3065 a b) := tc_inv a b (p29212 a b)
theorem p29214 : (c2489 a b) = (c3321 a b) := tc_sym (p29210 a b)
theorem p29215 : (c2488 a b) = (c2486 a b) := tc_col a b (p29214 a b) (p8156 a b) (p10751 a b)
theorem p29216 : (c2486 a b) = (c2488 a b) := tc_sym (p29215 a b)
theorem p29217 : (c2488 a b) = (c2486 a b) := tc_sym (p29216 a b)
theorem p29218 : (c2486 a b) = (c2488 a b) := tc_sym (p29217 a b)
theorem p29219 : (c1888 a b) = (c1882 a b) := tc_col a b (p29218 a b) (p8148 a b) (p8154 a b)
theorem p29220 : (c1882 a b) = (c1888 a b) := tc_sym (p29219 a b)
theorem p29221 : (c1888 a b) = (c1882 a b) := tc_sym (p29220 a b)
theorem p29222 : (c2486 a b) = (c2488 a b) := tc_sym (p29217 a b)
theorem p29223 : (c2487 a b) = (c5300 a b) := tc_col a b (p29222 a b) (p8149 a b) (p20075 a b)
theorem p29224 : (c5300 a b) = (c2487 a b) := tc_sym (p29223 a b)
theorem p29225 : (c2486 a b) = (c2488 a b) := tc_sym (p29217 a b)
theorem p29226 : (c2486 a b) * TCGen.eval a b TCGen.B = (c2489 a b) := tc_cong a b (p29225 a b) (p8155 a b) rfl
theorem p29227 : (c2489 a b) * TCGen.eval a b TCGen.b = (c2486 a b) := tc_inv a b (p29226 a b)
theorem p29228 : (c1882 a b) = (c1888 a b) := tc_sym (p29221 a b)
theorem p29229 : (c1882 a b) * TCGen.eval a b TCGen.a = (c2486 a b) := tc_cong a b (p29228 a b) (p8147 a b) rfl
theorem p29230 : (c2486 a b) * TCGen.eval a b TCGen.A = (c1882 a b) := tc_inv a b (p29229 a b)
theorem p29231 : (c1882 a b) = (c1888 a b) := tc_sym (p29221 a b)
theorem p29232 : (c1883 a b) = (c1784 a b) := tc_col a b (p29231 a b) (p5863 a b) (p5877 a b)
theorem p29233 : (c1784 a b) = (c1883 a b) := tc_sym (p29232 a b)
theorem p29234 : (c1883 a b) = (c1784 a b) := tc_sym (p29233 a b)
theorem p29235 : (c2487 a b) = (c5300 a b) := tc_sym (p29224 a b)
theorem p29236 : (c3312 a b) = (c5299 a b) := tc_col a b (p29235 a b) (p10728 a b) (p20073 a b)
theorem p29237 : (c5299 a b) = (c3312 a b) := tc_sym (p29236 a b)
theorem p29238 : (c1784 a b) = (c1883 a b) := tc_sym (p29234 a b)
theorem p29239 : (c1742 a b) = (c1884 a b) := tc_col a b (p29238 a b) (p5535 a b) (p5865 a b)
theorem p29240 : (c1884 a b) = (c1742 a b) := tc_sym (p29239 a b)
theorem p29241 : (c1784 a b) = (c1883 a b) := tc_sym (p29234 a b)
theorem p29242 : (c1784 a b) * TCGen.eval a b TCGen.b = (c1882 a b) := tc_cong a b (p29241 a b) (p5864 a b) rfl
theorem p29243 : (c1882 a b) * TCGen.eval a b TCGen.B = (c1784 a b) := tc_inv a b (p29242 a b)
theorem p29244 : (c3312 a b) = (c5299 a b) := tc_sym (p29237 a b)
theorem p29245 : (c3311 a b) = (c5298 a b) := tc_col a b (p29244 a b) (p10726 a b) (p20071 a b)
theorem p29246 : (c5298 a b) = (c3311 a b) := tc_sym (p29245 a b)
theorem p29247 : (c1742 a b) = (c1884 a b) := tc_sym (p29240 a b)
theorem p29248 : (c1887 a b) = (c1885 a b) := tc_col a b (p29247 a b) (p5873 a b) (p5867 a b)
theorem p29249 : (c1885 a b) = (c1887 a b) := tc_sym (p29248 a b)
theorem p29250 : (c1887 a b) = (c1885 a b) := tc_sym (p29249 a b)
theorem p29251 : (c3311 a b) = (c5298 a b) := tc_sym (p29246 a b)
theorem p29252 : (c3311 a b) * TCGen.eval a b TCGen.b = (c371 a b) := tc_cong a b (p29251 a b) (p20069 a b) rfl
theorem p29253 : (c371 a b) * TCGen.eval a b TCGen.B = (c3311 a b) := tc_inv a b (p29252 a b)
theorem p29254 : (c1885 a b) = (c1887 a b) := tc_sym (p29250 a b)
theorem p29255 : (c1885 a b) * TCGen.eval a b TCGen.b = (c1742 a b) := tc_cong a b (p29254 a b) (p5874 a b) rfl
theorem p29256 : (c1742 a b) * TCGen.eval a b TCGen.B = (c1885 a b) := tc_inv a b (p29255 a b)
theorem p29257 : (c4553 a b) * TCGen.eval a b TCGen.a = (c7119 a b) := rfl
theorem p29259 : (c7119 a b) * TCGen.eval a b TCGen.a = (c7120 a b) := rfl
theorem p29260 : (c7120 a b) * TCGen.eval a b TCGen.A = (c7119 a b) := tc_inv a b (p29259 a b)
theorem p29261 : (c7120 a b) * TCGen.eval a b TCGen.b = (c7121 a b) := rfl
theorem p29262 : (c7121 a b) * TCGen.eval a b TCGen.B = (c7120 a b) := tc_inv a b (p29261 a b)
theorem p29263 : (c7121 a b) * TCGen.eval a b TCGen.b = (c3623 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c223 a b)) (p19596 a b)) (p19592 a b)) (p298 a b)) (p17878 a b)) (p1263 a b)) (p18186 a b)) (p8348 a b)) (p15499 a b)) (p29257 a b)) (p29259 a b)) (p29261 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c223 a b)) (p18928 a b)) (p19267 a b)) (p28467 a b)) (p28884 a b)) rfl
theorem p29264 : (c3623 a b) * TCGen.eval a b TCGen.B = (c7121 a b) := tc_inv a b (p29263 a b)
theorem p29265 : (c3843 a b) * TCGen.eval a b TCGen.a = (c3692 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c223 a b)) (p19596 a b)) (p19592 a b)) (p18372 a b)) (p18374 a b)) (p1263 a b)) (p18186 a b)) (p28808 a b)) (p12681 a b)) (p12683 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c223 a b)) (p574 a b)) (p19310 a b)) (p28467 a b)) (p28884 a b)) (p11766 a b)) (p22420 a b)) rfl
theorem p29266 : (c3692 a b) * TCGen.eval a b TCGen.A = (c3843 a b) := tc_inv a b (p29265 a b)
theorem p29267 : (c4499 a b) * TCGen.eval a b TCGen.a = (c4224 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c223 a b)) (p19596 a b)) (p814 a b)) (p19607 a b)) (p991 a b)) (p1146 a b)) (p15818 a b)) (p15327 a b)) (p15325 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c223 a b)) (p574 a b)) (p576 a b)) (p578 a b)) (p1855 a b)) (p2304 a b)) (p14206 a b)) (p14450 a b)) rfl
theorem p29268 : (c4224 a b) * TCGen.eval a b TCGen.A = (c4499 a b) := tc_inv a b (p29267 a b)
theorem p29269 : (c2532 a b) * TCGen.eval a b TCGen.b = (c7122 a b) := rfl
theorem p29270 : (c7122 a b) * TCGen.eval a b TCGen.B = (c2532 a b) := tc_inv a b (p29269 a b)
theorem p29271 : (c7122 a b) * TCGen.eval a b TCGen.a = (c7123 a b) := rfl
theorem p29272 : (c7123 a b) * TCGen.eval a b TCGen.A = (c7122 a b) := tc_inv a b (p29271 a b)
theorem p29273 : (c7123 a b) * TCGen.eval a b TCGen.b = (c5763 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c223 a b)) (p19596 a b)) (p814 a b)) (p816 a b)) (p3962 a b)) (p4304 a b)) (p4306 a b)) (p15975 a b)) (p29269 a b)) (p29271 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c223 a b)) (p18928 a b)) (p18636 a b)) (p10136 a b)) (p19053 a b)) (p11556 a b)) (p23124 a b)) rfl
theorem p29274 : (c5763 a b) * TCGen.eval a b TCGen.B = (c7123 a b) := tc_inv a b (p29273 a b)
theorem p29275 : (c6476 a b) * TCGen.eval a b TCGen.B = (c3623 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19564 a b)) (p9770 a b)) (p20706 a b)) (p28611 a b)) (p26041 a b)) (p26043 a b)) (p26045 a b)) (p26047 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19310 a b)) (p28467 a b)) (p28884 a b)) rfl
theorem p29276 : (c6476 a b) = (c3622 a b) := tc_col_i a b (p29275 a b) (p11766 a b) rfl
theorem p29277 : (c3622 a b) = (c6476 a b) := tc_sym (p29276 a b)
theorem p29278 : (c6476 a b) = (c3622 a b) := tc_sym (p29277 a b)
theorem p29279 : (c3622 a b) = (c6476 a b) := tc_sym (p29278 a b)
theorem p29280 : (c3397 a b) = (c6477 a b) := tc_col a b (p29279 a b) (p11764 a b) (p26049 a b)
theorem p29281 : (c6477 a b) = (c3397 a b) := tc_sym (p29280 a b)
theorem p29282 : (c3622 a b) = (c6476 a b) := tc_sym (p29278 a b)
theorem p29283 : (c3622 a b) * TCGen.eval a b TCGen.A = (c6475 a b) := tc_cong a b (p29282 a b) (p26048 a b) rfl
theorem p29284 : (c6475 a b) * TCGen.eval a b TCGen.a = (c3622 a b) := tc_inv a b (p29283 a b)
theorem p29285 : (c3397 a b) = (c6477 a b) := tc_sym (p29281 a b)
theorem p29286 : (c3396 a b) = (c6478 a b) := tc_col a b (p29285 a b) (p10992 a b) (p26051 a b)
theorem p29287 : (c6478 a b) = (c3396 a b) := tc_sym (p29286 a b)
theorem p29288 : (c3396 a b) = (c6478 a b) := tc_sym (p29287 a b)
theorem p29289 : (c6527 a b) = (c6436 a b) := tc_col a b (p29288 a b) (p26199 a b) (p26053 a b)
theorem p29290 : (c6436 a b) = (c6527 a b) := tc_sym (p29289 a b)
theorem p29291 : (c6527 a b) = (c6436 a b) := tc_sym (p29290 a b)
theorem p29292 : (c6436 a b) = (c6527 a b) := tc_sym (p29291 a b)
theorem p29293 : (c3955 a b) = (c6528 a b) := tc_col a b (p29292 a b) (p25856 a b) (p26201 a b)
theorem p29294 : (c6528 a b) = (c3955 a b) := tc_sym (p29293 a b)
theorem p29295 : (c6436 a b) = (c6527 a b) := tc_sym (p29291 a b)
theorem p29296 : (c6436 a b) * TCGen.eval a b TCGen.A = (c3396 a b) := tc_cong a b (p29295 a b) (p26200 a b) rfl
theorem p29297 : (c3396 a b) * TCGen.eval a b TCGen.a = (c6436 a b) := tc_inv a b (p29296 a b)
theorem p29298 : (c3955 a b) = (c6528 a b) := tc_sym (p29294 a b)
theorem p29299 : (c3954 a b) = (c6529 a b) := tc_col a b (p29298 a b) (p13057 a b) (p26203 a b)
theorem p29300 : (c6529 a b) = (c3954 a b) := tc_sym (p29299 a b)
theorem p29301 : (c3954 a b) = (c6529 a b) := tc_sym (p29300 a b)
theorem p29302 : (c6521 a b) = (c6530 a b) := tc_col a b (p29301 a b) (p26163 a b) (p26205 a b)
theorem p29303 : (c6530 a b) = (c6521 a b) := tc_sym (p29302 a b)
theorem p29304 : (c6521 a b) = (c6530 a b) := tc_sym (p29303 a b)
theorem p29305 : (c6521 a b) * TCGen.eval a b TCGen.a = (c6531 a b) := tc_cong a b (p29304 a b) (p26207 a b) rfl
theorem p29306 : (c6531 a b) * TCGen.eval a b TCGen.A = (c6521 a b) := tc_inv a b (p29305 a b)
theorem p29307 : (c6521 a b) = (c6530 a b) := tc_sym (p29303 a b)
theorem p29308 : (c6521 a b) * TCGen.eval a b TCGen.b = (c6718 a b) := tc_cong a b (p29307 a b) (p27048 a b) rfl
theorem p29310 : (c6521 a b) = (c6530 a b) := tc_sym (p29303 a b)
theorem p29311 : (c6521 a b) * TCGen.eval a b TCGen.B = (c6647 a b) := tc_cong a b (p29310 a b) (p26565 a b) rfl
theorem p29313 : (c4197 a b) * TCGen.eval a b TCGen.a = (c749 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19564 a b)) (p9770 a b)) (p19589 a b)) (p2168 a b)) (p28511 a b)) (p28507 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p575 a b)) (p18956 a b)) (p300 a b)) (p19593 a b)) (p19601 a b)) (p18222 a b)) (p18586 a b)) (p4772 a b)) (p4557 a b)) rfl
theorem p29314 : (c4197 a b) = (c5225 a b) := tc_col_i a b (p29313 a b) (p18887 a b) rfl
theorem p29315 : (c5225 a b) = (c4197 a b) := tc_sym (p29314 a b)
theorem p29316 : (c4197 a b) = (c5225 a b) := tc_sym (p29315 a b)
theorem p29317 : (c4197 a b) * TCGen.eval a b TCGen.a = (c749 a b) := tc_cong a b (p29316 a b) (p18888 a b) rfl
theorem p29318 : (c749 a b) * TCGen.eval a b TCGen.A = (c4197 a b) := tc_inv a b (p29317 a b)
theorem p29319 : (c4197 a b) = (c5225 a b) := tc_sym (p29315 a b)
theorem p29320 : (c3352 a b) = (c5965 a b) := tc_col a b (p29319 a b) (p28508 a b) (p25846 a b)
theorem p29321 : (c5965 a b) = (c3352 a b) := tc_sym (p29320 a b)
theorem p29322 : (c4197 a b) = (c5225 a b) := tc_sym (p29315 a b)
theorem p29323 : (c4198 a b) = (c2660 a b) := tc_col a b (p29322 a b) (p14380 a b) (p25849 a b)
theorem p29324 : (c2660 a b) = (c4198 a b) := tc_sym (p29323 a b)
theorem p29325 : (c4198 a b) = (c2660 a b) := tc_sym (p29324 a b)
theorem p29326 : (c4197 a b) = (c5225 a b) := tc_sym (p29315 a b)
theorem p29327 : (c4207 a b) = (c5983 a b) := tc_col a b (p29326 a b) (p14410 a b) (p25852 a b)
theorem p29328 : (c5983 a b) = (c4207 a b) := tc_sym (p29327 a b)
theorem p29329 : (c3352 a b) = (c5965 a b) := tc_sym (p29321 a b)
theorem p29330 : (c3628 a b) = (c5964 a b) := tc_col a b (p29329 a b) (p11777 a b) (p23923 a b)
theorem p29331 : (c5964 a b) = (c3628 a b) := tc_sym (p29330 a b)
theorem p29332 : (c2660 a b) = (c4198 a b) := tc_sym (p29325 a b)
theorem p29333 : (c5926 a b) = (c4199 a b) := tc_col a b (p29332 a b) (p23822 a b) (p14382 a b)
theorem p29334 : (c4199 a b) = (c5926 a b) := tc_sym (p29333 a b)
theorem p29335 : (c5926 a b) = (c4199 a b) := tc_sym (p29334 a b)
theorem p29336 : (c2660 a b) = (c4198 a b) := tc_sym (p29325 a b)
theorem p29337 : (c2660 a b) * TCGen.eval a b TCGen.B = (c4197 a b) := tc_cong a b (p29336 a b) (p14381 a b) rfl
theorem p29338 : (c4197 a b) * TCGen.eval a b TCGen.b = (c2660 a b) := tc_inv a b (p29337 a b)
theorem p29339 : (c4207 a b) = (c5983 a b) := tc_sym (p29328 a b)
theorem p29340 : (c4208 a b) = (c5926 a b) := tc_col a b (p29339 a b) (p14412 a b) (p25065 a b)
theorem p29341 : (c4208 a b) = (c4199 a b) := tc_trans (p29340 a b) (p29335 a b)
theorem p29342 : (c4199 a b) = (c4208 a b) := tc_sym (p29341 a b)
theorem p29343 : (c4208 a b) = (c4199 a b) := tc_sym (p29342 a b)
theorem p29344 : (c3628 a b) = (c5964 a b) := tc_sym (p29331 a b)
theorem p29345 : (c5238 a b) = (c5963 a b) := tc_col a b (p29344 a b) (p28539 a b) (p23921 a b)
theorem p29346 : (c5963 a b) = (c5238 a b) := tc_sym (p29345 a b)
theorem p29347 : (c4199 a b) = (c5926 a b) := tc_sym (p29335 a b)
theorem p29348 : (c4200 a b) = (c5927 a b) := tc_col a b (p29347 a b) (p14384 a b) (p23823 a b)
theorem p29349 : (c5927 a b) = (c4200 a b) := tc_sym (p29348 a b)
theorem p29350 : (c4199 a b) = (c5926 a b) := tc_sym (p29335 a b)
theorem p29351 : (c4199 a b) * TCGen.eval a b TCGen.A = (c5924 a b) := tc_cong a b (p29350 a b) (p23820 a b) rfl
theorem p29352 : (c5924 a b) * TCGen.eval a b TCGen.a = (c4199 a b) := tc_inv a b (p29351 a b)
theorem p29353 : (c4199 a b) = (c5926 a b) := tc_sym (p29335 a b)
theorem p29354 : (c4199 a b) * TCGen.eval a b TCGen.B = (c2660 a b) := tc_cong a b (p29353 a b) (p23821 a b) rfl
theorem p29355 : (c2660 a b) * TCGen.eval a b TCGen.b = (c4199 a b) := tc_inv a b (p29354 a b)
theorem p29356 : (c4199 a b) = (c4208 a b) := tc_sym (p29343 a b)
theorem p29357 : (c4200 a b) = (c4209 a b) := tc_col a b (p29356 a b) (p14384 a b) (p14414 a b)
theorem p29358 : (c4209 a b) = (c4200 a b) := tc_sym (p29357 a b)
theorem p29359 : (c4199 a b) = (c4208 a b) := tc_sym (p29343 a b)
theorem p29360 : (c4199 a b) * TCGen.eval a b TCGen.b = (c4207 a b) := tc_cong a b (p29359 a b) (p14413 a b) rfl
theorem p29361 : (c4207 a b) * TCGen.eval a b TCGen.B = (c4199 a b) := tc_inv a b (p29360 a b)
theorem p29362 : (c5238 a b) = (c5963 a b) := tc_sym (p29346 a b)
theorem p29363 : (c5238 a b) * TCGen.eval a b TCGen.B = (c5962 a b) := tc_cong a b (p29362 a b) (p23919 a b) rfl
theorem p29364 : (c5962 a b) * TCGen.eval a b TCGen.b = (c5238 a b) := tc_inv a b (p29363 a b)
theorem p29365 : (c4200 a b) = (c5927 a b) := tc_sym (p29349 a b)
theorem p29366 : (c4200 a b) * TCGen.eval a b TCGen.b = (c5928 a b) := tc_cong a b (p29365 a b) (p23825 a b) rfl
theorem p29367 : (c5928 a b) * TCGen.eval a b TCGen.B = (c4200 a b) := tc_inv a b (p29366 a b)
theorem p29368 : (c4200 a b) = (c4209 a b) := tc_sym (p29358 a b)
theorem p29369 : (c4201 a b) = (c4210 a b) := tc_col a b (p29368 a b) (p14386 a b) (p14416 a b)
theorem p29370 : (c4210 a b) = (c4201 a b) := tc_sym (p29369 a b)
theorem p29371 : (c4201 a b) = (c4210 a b) := tc_sym (p29370 a b)
theorem p29372 : (c4201 a b) * TCGen.eval a b TCGen.B = (c4211 a b) := tc_cong a b (p29371 a b) (p14418 a b) rfl
theorem p29373 : (c4211 a b) * TCGen.eval a b TCGen.b = (c4201 a b) := tc_inv a b (p29372 a b)
theorem p29374 : (c4291 a b) * TCGen.eval a b TCGen.a = (c3357 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19564 a b)) (p9770 a b)) (p19589 a b)) (p578 a b)) (p580 a b)) (p249 a b)) (p14084 a b)) (p1977 a b)) (p14105 a b)) (p5581 a b)) (p1972 a b)) (p19230 a b)) (p19223 a b)) (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19310 a b)) (p28467 a b)) rfl
theorem p29375 : (c4291 a b) = (c3623 a b) := tc_col_i a b (p29374 a b) (p28884 a b) rfl
theorem p29376 : (c3623 a b) = (c4291 a b) := tc_sym (p29375 a b)
theorem p29377 : (c4291 a b) = (c3623 a b) := tc_sym (p29376 a b)
theorem p29378 : (c3623 a b) = (c4291 a b) := tc_sym (p29377 a b)
theorem p29379 : (c3623 a b) * TCGen.eval a b TCGen.A = (c1248 a b) := tc_cong a b (p29378 a b) (p19224 a b) rfl
theorem p29381 : (c3623 a b) = (c4291 a b) := tc_sym (p29377 a b)
theorem p29382 : (c3622 a b) = (c4683 a b) := tc_col a b (p29381 a b) (p11766 a b) (p16149 a b)
theorem p29383 : (c4683 a b) = (c3622 a b) := tc_sym (p29382 a b)
theorem p29384 : (c3623 a b) = (c4291 a b) := tc_sym (p29377 a b)
theorem p29385 : (c7121 a b) = (c4290 a b) := tc_col a b (p29384 a b) (p29264 a b) (p14704 a b)
theorem p29386 : (c4290 a b) = (c7121 a b) := tc_sym (p29385 a b)
theorem p29387 : (c7121 a b) = (c4290 a b) := tc_sym (p29386 a b)
theorem p29388 : (c3622 a b) = (c4683 a b) := tc_sym (p29383 a b)
theorem p29389 : (c3397 a b) = (c4684 a b) := tc_col a b (p29388 a b) (p11764 a b) (p16151 a b)
theorem p29390 : (c4684 a b) = (c3397 a b) := tc_sym (p29389 a b)
theorem p29391 : (c3622 a b) = (c4683 a b) := tc_sym (p29383 a b)
theorem p29392 : (c3692 a b) = (c5189 a b) := tc_col a b (p29391 a b) (p22420 a b) (p19002 a b)
theorem p29393 : (c5189 a b) = (c3692 a b) := tc_sym (p29392 a b)
theorem p29394 : (c4290 a b) = (c7121 a b) := tc_sym (p29387 a b)
theorem p29395 : (c4290 a b) * TCGen.eval a b TCGen.b = (c3623 a b) := tc_cong a b (p29394 a b) (p29263 a b) rfl
theorem p29396 : (c3623 a b) * TCGen.eval a b TCGen.B = (c4290 a b) := tc_inv a b (p29395 a b)
theorem p29397 : (c4290 a b) = (c7121 a b) := tc_sym (p29387 a b)
theorem p29398 : (c5198 a b) = (c7120 a b) := tc_col a b (p29397 a b) (p19005 a b) (p29262 a b)
theorem p29399 : (c7120 a b) = (c5198 a b) := tc_sym (p29398 a b)
theorem p29400 : (c3397 a b) = (c4684 a b) := tc_sym (p29390 a b)
theorem p29401 : (c3396 a b) = (c4685 a b) := tc_col a b (p29400 a b) (p10992 a b) (p16153 a b)
theorem p29402 : (c4685 a b) = (c3396 a b) := tc_sym (p29401 a b)
theorem p29403 : (c3692 a b) = (c5189 a b) := tc_sym (p29393 a b)
theorem p29404 : (c3691 a b) = (c4917 a b) := tc_col a b (p29403 a b) (p12245 a b) (p22485 a b)
theorem p29405 : (c4917 a b) = (c3691 a b) := tc_sym (p29404 a b)
theorem p29406 : (c5198 a b) = (c7120 a b) := tc_sym (p29399 a b)
theorem p29407 : (c5198 a b) * TCGen.eval a b TCGen.A = (c7119 a b) := tc_cong a b (p29406 a b) (p29260 a b) rfl
theorem p29408 : (c7119 a b) * TCGen.eval a b TCGen.a = (c5198 a b) := tc_inv a b (p29407 a b)
theorem p29409 : (c3396 a b) = (c4685 a b) := tc_sym (p29402 a b)
theorem p29410 : (c6436 a b) = (c4686 a b) := tc_col a b (p29409 a b) (p29297 a b) (p16155 a b)
theorem p29411 : (c4686 a b) = (c6436 a b) := tc_sym (p29410 a b)
theorem p29412 : (c6436 a b) = (c4686 a b) := tc_sym (p29411 a b)
theorem p29416 : (c3691 a b) = (c4917 a b) := tc_sym (p29405 a b)
theorem p29417 : (c3691 a b) * TCGen.eval a b TCGen.b = (c4916 a b) := tc_cong a b (p29416 a b) (p16806 a b) rfl
theorem p29418 : (c4916 a b) * TCGen.eval a b TCGen.B = (c3691 a b) := tc_inv a b (p29417 a b)
theorem p29419 : (c4686 a b) = (c6436 a b) := tc_sym (p29412 a b)
theorem p29420 : (c4686 a b) * TCGen.eval a b TCGen.a = (c3955 a b) := tc_cong a b (p29419 a b) (p25856 a b) rfl
theorem p29421 : (c3955 a b) * TCGen.eval a b TCGen.A = (c4686 a b) := tc_inv a b (p29420 a b)
theorem p29422 : (c4686 a b) = (c6436 a b) := tc_sym (p29412 a b)
theorem p29423 : (c4686 a b) * TCGen.eval a b TCGen.A = (c3396 a b) := tc_cong a b (p29422 a b) (p29296 a b) rfl
theorem p29424 : (c3396 a b) * TCGen.eval a b TCGen.a = (c4686 a b) := tc_inv a b (p29423 a b)
theorem p29425 : (c4686 a b) = (c6436 a b) := tc_sym (p29412 a b)
theorem p29426 : (c4687 a b) = (c3858 a b) := tc_col a b (p29425 a b) (p16157 a b) (p25878 a b)
theorem p29427 : (c3858 a b) = (c4687 a b) := tc_sym (p29426 a b)
theorem p29428 : (c4687 a b) = (c3858 a b) := tc_sym (p29427 a b)
theorem p29429 : (c4686 a b) = (c6436 a b) := tc_sym (p29412 a b)
theorem p29430 : (c4686 a b) * TCGen.eval a b TCGen.B = (c3845 a b) := tc_cong a b (p29429 a b) (p25855 a b) rfl
theorem p29431 : (c3845 a b) * TCGen.eval a b TCGen.b = (c4686 a b) := tc_inv a b (p29430 a b)
theorem p29432 : (c3858 a b) = (c4687 a b) := tc_sym (p29428 a b)
theorem p29433 : (c3903 a b) = (c4688 a b) := tc_col a b (p29432 a b) (p12882 a b) (p16159 a b)
theorem p29434 : (c4688 a b) = (c3903 a b) := tc_sym (p29433 a b)
theorem p29435 : (c3858 a b) = (c4687 a b) := tc_sym (p29428 a b)
theorem p29436 : (c3858 a b) * TCGen.eval a b TCGen.B = (c4686 a b) := tc_cong a b (p29435 a b) (p16158 a b) rfl
theorem p29437 : (c4686 a b) * TCGen.eval a b TCGen.b = (c3858 a b) := tc_inv a b (p29436 a b)
theorem p29438 : (c3903 a b) = (c4688 a b) := tc_sym (p29434 a b)
theorem p29439 : (c3903 a b) * TCGen.eval a b TCGen.b = (c2257 a b) := tc_cong a b (p29438 a b) (p16533 a b) rfl
theorem p29440 : (c2257 a b) * TCGen.eval a b TCGen.B = (c3903 a b) := tc_inv a b (p29439 a b)
theorem p29441 : (c3903 a b) = (c4688 a b) := tc_sym (p29434 a b)
theorem p29442 : (c3902 a b) = (c4689 a b) := tc_col a b (p29441 a b) (p12880 a b) (p16161 a b)
theorem p29443 : (c4689 a b) = (c3902 a b) := tc_sym (p29442 a b)
theorem p29444 : (c3902 a b) = (c4689 a b) := tc_sym (p29443 a b)
theorem p29445 : (c3902 a b) * TCGen.eval a b TCGen.a = (c516 a b) := tc_cong a b (p29444 a b) (p21345 a b) rfl
theorem p29446 : (c516 a b) * TCGen.eval a b TCGen.A = (c3902 a b) := tc_inv a b (p29445 a b)
theorem p29447 : (c3902 a b) = (c4689 a b) := tc_sym (p29443 a b)
theorem p29448 : (c3901 a b) = (c4777 a b) := tc_col a b (p29447 a b) (p12878 a b) (p16415 a b)
theorem p29449 : (c4777 a b) = (c3901 a b) := tc_sym (p29448 a b)
theorem p29450 : (c3902 a b) = (c4689 a b) := tc_sym (p29443 a b)
theorem p29451 : (c3902 a b) * TCGen.eval a b TCGen.B = (c2258 a b) := tc_cong a b (p29450 a b) (p16407 a b) rfl
theorem p29452 : (c2258 a b) * TCGen.eval a b TCGen.b = (c3902 a b) := tc_inv a b (p29451 a b)
theorem p29453 : (c3901 a b) = (c4777 a b) := tc_sym (p29449 a b)
theorem p29454 : (c3901 a b) * TCGen.eval a b TCGen.A = (c4788 a b) := tc_cong a b (p29453 a b) (p16446 a b) rfl
theorem p29455 : (c4788 a b) * TCGen.eval a b TCGen.a = (c3901 a b) := tc_inv a b (p29454 a b)
theorem p29456 : (c3901 a b) = (c4777 a b) := tc_sym (p29449 a b)
theorem p29457 : (c3901 a b) * TCGen.eval a b TCGen.b = (c4854 a b) := tc_cong a b (p29456 a b) (p16652 a b) rfl
theorem p29458 : (c4854 a b) * TCGen.eval a b TCGen.B = (c3901 a b) := tc_inv a b (p29457 a b)
theorem p29459 : (c3901 a b) = (c4777 a b) := tc_sym (p29449 a b)
theorem p29460 : (c3900 a b) = (c4776 a b) := tc_col a b (p29459 a b) (p12876 a b) (p16413 a b)
theorem p29461 : (c4776 a b) = (c3900 a b) := tc_sym (p29460 a b)
theorem p29462 : (c3900 a b) = (c4776 a b) := tc_sym (p29461 a b)
theorem p29463 : (c3201 a b) = (c6726 a b) := tc_col a b (p29462 a b) (p12874 a b) (p27067 a b)
theorem p29464 : (c6726 a b) = (c3201 a b) := tc_sym (p29463 a b)
theorem p29465 : (c3900 a b) = (c4776 a b) := tc_sym (p29461 a b)
theorem p29466 : (c7073 a b) = (c4775 a b) := tc_col a b (p29465 a b) (p28227 a b) (p16411 a b)
theorem p29467 : (c4775 a b) = (c7073 a b) := tc_sym (p29466 a b)
theorem p29468 : (c7073 a b) = (c4775 a b) := tc_sym (p29467 a b)
theorem p29469 : (c3900 a b) = (c4776 a b) := tc_sym (p29461 a b)
theorem p29470 : (c5236 a b) = (c4849 a b) := tc_col a b (p29469 a b) (p19382 a b) (p16640 a b)
theorem p29471 : (c4849 a b) = (c5236 a b) := tc_sym (p29470 a b)
theorem p29472 : (c5236 a b) = (c4849 a b) := tc_sym (p29471 a b)
theorem p29473 : (c3201 a b) = (c6726 a b) := tc_sym (p29464 a b)
theorem p29474 : (c2138 a b) = (c6727 a b) := tc_col a b (p29473 a b) (p26973 a b) (p27069 a b)
theorem p29475 : (c6727 a b) = (c2138 a b) := tc_sym (p29474 a b)
theorem p29476 : (c4775 a b) = (c7073 a b) := tc_sym (p29468 a b)
theorem p29477 : (c4775 a b) * TCGen.eval a b TCGen.a = (c3900 a b) := tc_cong a b (p29476 a b) (p28226 a b) rfl
theorem p29478 : (c3900 a b) * TCGen.eval a b TCGen.A = (c4775 a b) := tc_inv a b (p29477 a b)
theorem p29479 : (c4775 a b) = (c7073 a b) := tc_sym (p29468 a b)
theorem p29480 : (c5284 a b) = (c7075 a b) := tc_col a b (p29479 a b) (p21328 a b) (p28234 a b)
theorem p29481 : (c7075 a b) = (c5284 a b) := tc_sym (p29480 a b)
theorem p29482 : (c4775 a b) = (c7073 a b) := tc_sym (p29468 a b)
theorem p29483 : (c4775 a b) * TCGen.eval a b TCGen.B = (c7072 a b) := tc_cong a b (p29482 a b) (p28225 a b) rfl
theorem p29484 : (c7072 a b) * TCGen.eval a b TCGen.b = (c4775 a b) := tc_inv a b (p29483 a b)
theorem p29485 : (c4849 a b) = (c5236 a b) := tc_sym (p29472 a b)
theorem p29486 : (c4848 a b) = (c3734 a b) := tc_col a b (p29485 a b) (p16638 a b) (p28582 a b)
theorem p29487 : (c3734 a b) = (c4848 a b) := tc_sym (p29486 a b)
theorem p29488 : (c4848 a b) = (c3734 a b) := tc_sym (p29487 a b)
theorem p29489 : (c4849 a b) = (c5236 a b) := tc_sym (p29472 a b)
theorem p29490 : (c4849 a b) * TCGen.eval a b TCGen.b = (c3900 a b) := tc_cong a b (p29489 a b) (p19381 a b) rfl
theorem p29491 : (c3900 a b) * TCGen.eval a b TCGen.B = (c4849 a b) := tc_inv a b (p29490 a b)
theorem p29492 : (c2138 a b) = (c6727 a b) := tc_sym (p29475 a b)
theorem p29493 : (c2137 a b) = (c6728 a b) := tc_col a b (p29492 a b) (p6728 a b) (p27071 a b)
theorem p29494 : (c6728 a b) = (c2137 a b) := tc_sym (p29493 a b)
theorem p29495 : (c5284 a b) = (c7075 a b) := tc_sym (p29481 a b)
theorem p29496 : (c5640 a b) = (c7071 a b) := tc_col a b (p29495 a b) (p27198 a b) (p28232 a b)
theorem p29497 : (c7071 a b) = (c5640 a b) := tc_sym (p29496 a b)
theorem p29498 : (c3734 a b) = (c4848 a b) := tc_sym (p29488 a b)
theorem p29499 : (c3734 a b) * TCGen.eval a b TCGen.a = (c4849 a b) := tc_cong a b (p29498 a b) (p16637 a b) rfl
theorem p29500 : (c4849 a b) * TCGen.eval a b TCGen.A = (c3734 a b) := tc_inv a b (p29499 a b)
theorem p29501 : (c3734 a b) = (c4848 a b) := tc_sym (p29488 a b)
theorem p29502 : (c3733 a b) = (c4847 a b) := tc_col a b (p29501 a b) (p12359 a b) (p16636 a b)
theorem p29503 : (c4847 a b) = (c3733 a b) := tc_sym (p29502 a b)
theorem p29504 : (c2137 a b) = (c6728 a b) := tc_sym (p29494 a b)
theorem p29505 : (c5726 a b) = (c6729 a b) := tc_col a b (p29504 a b) (p23149 a b) (p27073 a b)
theorem p29506 : (c6729 a b) = (c5726 a b) := tc_sym (p29505 a b)
theorem p29507 : (c5640 a b) = (c7071 a b) := tc_sym (p29497 a b)
theorem p29508 : (c5639 a b) = (c7023 a b) := tc_col a b (p29507 a b) (p22007 a b) (p28221 a b)
theorem p29509 : (c7023 a b) = (c5639 a b) := tc_sym (p29508 a b)
theorem p29510 : (c5640 a b) = (c7071 a b) := tc_sym (p29497 a b)
theorem p29511 : (c5640 a b) * TCGen.eval a b TCGen.b = (c7072 a b) := tc_cong a b (p29510 a b) (p28222 a b) rfl
theorem p29512 : (c7072 a b) * TCGen.eval a b TCGen.B = (c5640 a b) := tc_inv a b (p29511 a b)
theorem p29513 : (c3733 a b) = (c4847 a b) := tc_sym (p29503 a b)
theorem p29514 : (c3732 a b) = (c4846 a b) := tc_col a b (p29513 a b) (p12357 a b) (p16634 a b)
theorem p29515 : (c4846 a b) = (c3732 a b) := tc_sym (p29514 a b)
theorem p29516 : (c5726 a b) = (c6729 a b) := tc_sym (p29506 a b)
theorem p29517 : (c5727 a b) = (c6599 a b) := tc_col a b (p29516 a b) (p22928 a b) (p27075 a b)
theorem p29518 : (c6599 a b) = (c5727 a b) := tc_sym (p29517 a b)
theorem p29519 : (c5639 a b) = (c7023 a b) := tc_sym (p29509 a b)
theorem p29520 : (c5639 a b) * TCGen.eval a b TCGen.A = (c6956 a b) := tc_cong a b (p29519 a b) (p28097 a b) rfl
theorem p29521 : (c6956 a b) * TCGen.eval a b TCGen.a = (c5639 a b) := tc_inv a b (p29520 a b)
theorem p29522 : (c5639 a b) = (c7023 a b) := tc_sym (p29509 a b)
theorem p29523 : (c5639 a b) * TCGen.eval a b TCGen.b = (c7024 a b) := tc_cong a b (p29522 a b) (p28098 a b) rfl
theorem p29524 : (c7024 a b) * TCGen.eval a b TCGen.B = (c5639 a b) := tc_inv a b (p29523 a b)
theorem p29525 : (c5639 a b) = (c7023 a b) := tc_sym (p29509 a b)
theorem p29526 : (c5638 a b) = (c7026 a b) := tc_col a b (p29525 a b) (p22005 a b) (p28104 a b)
theorem p29527 : (c7026 a b) = (c5638 a b) := tc_sym (p29526 a b)
theorem p29528 : (c3732 a b) = (c4846 a b) := tc_sym (p29515 a b)
theorem p29529 : (c3732 a b) * TCGen.eval a b TCGen.B = (c4845 a b) := tc_cong a b (p29528 a b) (p16632 a b) rfl
theorem p29530 : (c4845 a b) * TCGen.eval a b TCGen.b = (c3732 a b) := tc_inv a b (p29529 a b)
theorem p29531 : (c5727 a b) = (c6599 a b) := tc_sym (p29518 a b)
theorem p29532 : (c5727 a b) * TCGen.eval a b TCGen.b = (c3556 a b) := tc_cong a b (p29531 a b) (p26787 a b) rfl
theorem p29533 : (c3556 a b) * TCGen.eval a b TCGen.B = (c5727 a b) := tc_inv a b (p29532 a b)
theorem p29534 : (c5727 a b) = (c6599 a b) := tc_sym (p29518 a b)
theorem p29535 : (c5728 a b) = (c6600 a b) := tc_col a b (p29534 a b) (p22930 a b) (p26442 a b)
theorem p29536 : (c6600 a b) = (c5728 a b) := tc_sym (p29535 a b)
theorem p29537 : (c5638 a b) = (c7026 a b) := tc_sym (p29527 a b)
theorem p29538 : (c5638 a b) * TCGen.eval a b TCGen.B = (c7027 a b) := tc_cong a b (p29537 a b) (p28106 a b) rfl
theorem p29539 : (c7027 a b) * TCGen.eval a b TCGen.b = (c5638 a b) := tc_inv a b (p29538 a b)
theorem p29540 : (c5728 a b) = (c6600 a b) := tc_sym (p29536 a b)
theorem p29541 : (c5729 a b) = (c6589 a b) := tc_col a b (p29540 a b) (p22932 a b) (p26444 a b)
theorem p29542 : (c6589 a b) = (c5729 a b) := tc_sym (p29541 a b)
theorem p29543 : (c5729 a b) = (c6589 a b) := tc_sym (p29542 a b)
theorem p29544 : (c5729 a b) * TCGen.eval a b TCGen.B = (c6490 a b) := tc_cong a b (p29543 a b) (p26364 a b) rfl
theorem p29545 : (c6490 a b) * TCGen.eval a b TCGen.b = (c5729 a b) := tc_inv a b (p29544 a b)
theorem p29546 : (c6562 a b) * TCGen.eval a b TCGen.b = (c7124 a b) := rfl
theorem p29547 : (c7124 a b) * TCGen.eval a b TCGen.B = (c6562 a b) := tc_inv a b (p29546 a b)
theorem p29548 : (c7124 a b) * TCGen.eval a b TCGen.a = (c6752 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19564 a b)) (p9770 a b)) (p3937 a b)) (p28695 a b)) (p4341 a b)) (p26295 a b)) (p26297 a b)) (p29546 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p575 a b)) (p18928 a b)) (p2808 a b)) (p2990 a b)) (p5852 a b)) (p20478 a b)) (p27249 a b)) rfl
theorem p29549 : (c6752 a b) * TCGen.eval a b TCGen.A = (c7124 a b) := tc_inv a b (p29548 a b)
theorem p29550 : (c6524 a b) * TCGen.eval a b TCGen.A = (c7125 a b) := rfl
theorem p29551 : (c7125 a b) * TCGen.eval a b TCGen.a = (c6524 a b) := tc_inv a b (p29550 a b)
theorem p29552 : (c7125 a b) * TCGen.eval a b TCGen.a = (c5679 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19564 a b)) (p9770 a b)) (p20706 a b)) (p28614 a b)) (p28615 a b)) (p28611 a b)) (p26172 a b)) (p29550 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19564 a b)) (p19545 a b)) (p3742 a b)) (p22828 a b)) (p22827 a b)) (p11566 a b)) (p22507 a b)) rfl
theorem p29553 : (c6524 a b) = (c5679 a b) := tc_col a b rfl (p29551 a b) (p29552 a b)
theorem p29554 : (c5679 a b) = (c6524 a b) := tc_sym (p29553 a b)
theorem p29555 : (c6524 a b) = (c5679 a b) := tc_sym (p29554 a b)
theorem p29556 : (c5679 a b) = (c6524 a b) := tc_sym (p29555 a b)
theorem p29557 : (c3585 a b) = (c3441 a b) := tc_col a b (p29556 a b) (p22506 a b) (p26174 a b)
theorem p29558 : (c3441 a b) = (c3585 a b) := tc_sym (p29557 a b)
theorem p29559 : (c3585 a b) = (c3441 a b) := tc_sym (p29558 a b)
theorem p29560 : (c5679 a b) = (c6524 a b) := tc_sym (p29555 a b)
theorem p29561 : (c5679 a b) * TCGen.eval a b TCGen.A = (c7125 a b) := tc_cong a b (p29560 a b) (p29550 a b) rfl
theorem p29562 : (c7125 a b) * TCGen.eval a b TCGen.a = (c5679 a b) := tc_inv a b (p29561 a b)
theorem p29563 : (c5679 a b) = (c6524 a b) := tc_sym (p29555 a b)
theorem p29564 : (c5680 a b) = (c6472 a b) := tc_col a b (p29563 a b) (p22511 a b) (p26173 a b)
theorem p29565 : (c6472 a b) = (c5680 a b) := tc_sym (p29564 a b)
theorem p29566 : (c3441 a b) = (c3585 a b) := tc_sym (p29559 a b)
theorem p29567 : (c3440 a b) = (c3676 a b) := tc_col a b (p29566 a b) (p11098 a b) (p12208 a b)
theorem p29568 : (c3676 a b) = (c3440 a b) := tc_sym (p29567 a b)
theorem p29569 : (c3441 a b) = (c3585 a b) := tc_sym (p29559 a b)
theorem p29570 : (c3441 a b) * TCGen.eval a b TCGen.A = (c5679 a b) := tc_cong a b (p29569 a b) (p22507 a b) rfl
theorem p29571 : (c5679 a b) * TCGen.eval a b TCGen.a = (c3441 a b) := tc_inv a b (p29570 a b)
theorem p29572 : (c3441 a b) = (c3585 a b) := tc_sym (p29559 a b)
theorem p29573 : (c3441 a b) * TCGen.eval a b TCGen.b = (c1622 a b) := tc_cong a b (p29572 a b) (p12118 a b) rfl
theorem p29574 : (c1622 a b) * TCGen.eval a b TCGen.B = (c3441 a b) := tc_inv a b (p29573 a b)
theorem p29575 : (c3441 a b) = (c3585 a b) := tc_sym (p29559 a b)
theorem p29576 : (c3442 a b) = (c1253 a b) := tc_col a b (p29575 a b) (p11099 a b) (p11565 a b)
theorem p29577 : (c1253 a b) = (c3442 a b) := tc_sym (p29576 a b)
theorem p29578 : (c3442 a b) = (c1253 a b) := tc_sym (p29577 a b)
theorem p29579 : (c5680 a b) = (c6472 a b) := tc_sym (p29565 a b)
theorem p29580 : (c5680 a b) * TCGen.eval a b TCGen.a = (c6473 a b) := tc_cong a b (p29579 a b) (p26041 a b) rfl
theorem p29581 : (c6473 a b) * TCGen.eval a b TCGen.A = (c5680 a b) := tc_inv a b (p29580 a b)
theorem p29582 : (c5680 a b) = (c6472 a b) := tc_sym (p29565 a b)
theorem p29583 : (c5680 a b) * TCGen.eval a b TCGen.A = (c5395 a b) := tc_cong a b (p29582 a b) (p28612 a b) rfl
theorem p29584 : (c5395 a b) * TCGen.eval a b TCGen.a = (c5680 a b) := tc_inv a b (p29583 a b)
theorem p29585 : (c3440 a b) = (c3676 a b) := tc_sym (p29568 a b)
theorem p29586 : (c6628 a b) = (c3677 a b) := tc_col a b (p29585 a b) (p26521 a b) (p12210 a b)
theorem p29587 : (c3677 a b) = (c6628 a b) := tc_sym (p29586 a b)
theorem p29588 : (c6628 a b) = (c3677 a b) := tc_sym (p29587 a b)
theorem p29589 : (c3440 a b) = (c3676 a b) := tc_sym (p29568 a b)
theorem p29590 : (c3439 a b) = (c6231 a b) := tc_col a b (p29589 a b) (p11096 a b) (p24714 a b)
theorem p29591 : (c6231 a b) = (c3439 a b) := tc_sym (p29590 a b)
theorem p29592 : (c1253 a b) = (c3442 a b) := tc_sym (p29578 a b)
theorem p29593 : (c1252 a b) = (c3443 a b) := tc_col a b (p29592 a b) (p3743 a b) (p11101 a b)
theorem p29594 : (c3443 a b) = (c1252 a b) := tc_sym (p29593 a b)
theorem p29595 : (c1253 a b) = (c3442 a b) := tc_sym (p29578 a b)
theorem p29596 : (c1253 a b) * TCGen.eval a b TCGen.b = (c3441 a b) := tc_cong a b (p29595 a b) (p11100 a b) rfl
theorem p29597 : (c3441 a b) * TCGen.eval a b TCGen.B = (c1253 a b) := tc_inv a b (p29596 a b)
theorem p29598 : (c3677 a b) = (c6628 a b) := tc_sym (p29588 a b)
theorem p29599 : (c3677 a b) * TCGen.eval a b TCGen.A = (c6627 a b) := tc_cong a b (p29598 a b) (p26519 a b) rfl
theorem p29600 : (c6627 a b) * TCGen.eval a b TCGen.a = (c3677 a b) := tc_inv a b (p29599 a b)
theorem p29601 : (c3677 a b) = (c6628 a b) := tc_sym (p29588 a b)
theorem p29602 : (c3677 a b) * TCGen.eval a b TCGen.B = (c3440 a b) := tc_cong a b (p29601 a b) (p26520 a b) rfl
theorem p29603 : (c3440 a b) * TCGen.eval a b TCGen.b = (c3677 a b) := tc_inv a b (p29602 a b)
theorem p29604 : (c3439 a b) = (c6231 a b) := tc_sym (p29591 a b)
theorem p29605 : (c6433 a b) = (c6232 a b) := tc_col a b (p29604 a b) (p25795 a b) (p24716 a b)
theorem p29606 : (c6232 a b) = (c6433 a b) := tc_sym (p29605 a b)
theorem p29607 : (c6433 a b) = (c6232 a b) := tc_sym (p29606 a b)
theorem p29608 : (c1252 a b) = (c3443 a b) := tc_sym (p29594 a b)
theorem p29609 : (c2716 a b) = (c3444 a b) := tc_col a b (p29608 a b) (p19536 a b) (p11103 a b)
theorem p29610 : (c3444 a b) = (c2716 a b) := tc_sym (p29609 a b)
theorem p29611 : (c6232 a b) = (c6433 a b) := tc_sym (p29607 a b)
theorem p29612 : (c6232 a b) * TCGen.eval a b TCGen.a = (c2015 a b) := tc_cong a b (p29611 a b) (p25953 a b) rfl
theorem p29613 : (c2015 a b) * TCGen.eval a b TCGen.A = (c6232 a b) := tc_inv a b (p29612 a b)
theorem p29614 : (c6232 a b) = (c6433 a b) := tc_sym (p29607 a b)
theorem p29615 : (c6232 a b) * TCGen.eval a b TCGen.A = (c3439 a b) := tc_cong a b (p29614 a b) (p25796 a b) rfl
theorem p29616 : (c3439 a b) * TCGen.eval a b TCGen.a = (c6232 a b) := tc_inv a b (p29615 a b)
theorem p29617 : (c6232 a b) = (c6433 a b) := tc_sym (p29607 a b)
theorem p29618 : (c6233 a b) = (c6490 a b) := tc_col a b (p29617 a b) (p24718 a b) (p26092 a b)
theorem p29619 : (c6490 a b) = (c6233 a b) := tc_sym (p29618 a b)
theorem p29620 : (c6232 a b) = (c6433 a b) := tc_sym (p29607 a b)
theorem p29621 : (c6232 a b) * TCGen.eval a b TCGen.B = (c6508 a b) := tc_cong a b (p29620 a b) (p26133 a b) rfl
theorem p29622 : (c6508 a b) * TCGen.eval a b TCGen.b = (c6232 a b) := tc_inv a b (p29621 a b)
theorem p29623 : (c2716 a b) = (c3444 a b) := tc_sym (p29610 a b)
theorem p29624 : (c2717 a b) = (c3445 a b) := tc_col a b (p29623 a b) (p9021 a b) (p11105 a b)
theorem p29625 : (c3445 a b) = (c2717 a b) := tc_sym (p29624 a b)
theorem p29626 : (c6233 a b) = (c6490 a b) := tc_sym (p29619 a b)
theorem p29627 : (c3306 a b) = (c6504 a b) := tc_col a b (p29626 a b) (p27028 a b) (p26123 a b)
theorem p29628 : (c6504 a b) = (c3306 a b) := tc_sym (p29627 a b)
theorem p29629 : (c6233 a b) = (c6490 a b) := tc_sym (p29619 a b)
theorem p29630 : (c6233 a b) * TCGen.eval a b TCGen.A = (c6488 a b) := tc_cong a b (p29629 a b) (p26090 a b) rfl
theorem p29631 : (c6488 a b) * TCGen.eval a b TCGen.a = (c6233 a b) := tc_inv a b (p29630 a b)
theorem p29632 : (c6233 a b) = (c6490 a b) := tc_sym (p29619 a b)
theorem p29633 : (c6233 a b) * TCGen.eval a b TCGen.b = (c5729 a b) := tc_cong a b (p29632 a b) (p29545 a b) rfl
theorem p29634 : (c5729 a b) * TCGen.eval a b TCGen.B = (c6233 a b) := tc_inv a b (p29633 a b)
theorem p29635 : (c2717 a b) = (c3445 a b) := tc_sym (p29625 a b)
theorem p29636 : (c2823 a b) = (c3446 a b) := tc_col a b (p29635 a b) (p9299 a b) (p11107 a b)
theorem p29637 : (c3446 a b) = (c2823 a b) := tc_sym (p29636 a b)
theorem p29638 : (c3306 a b) = (c6504 a b) := tc_sym (p29628 a b)
theorem p29639 : (c3302 a b) = (c6505 a b) := tc_col a b (p29638 a b) (p10712 a b) (p26125 a b)
theorem p29640 : (c6505 a b) = (c3302 a b) := tc_sym (p29639 a b)
theorem p29641 : (c2823 a b) = (c3446 a b) := tc_sym (p29637 a b)
theorem p29642 : (c2822 a b) = (c3447 a b) := tc_col a b (p29641 a b) (p9297 a b) (p11109 a b)
theorem p29643 : (c3447 a b) = (c2822 a b) := tc_sym (p29642 a b)
theorem p29644 : (c3302 a b) = (c6505 a b) := tc_sym (p29640 a b)
theorem p29645 : (c3135 a b) = (c6506 a b) := tc_col a b (p29644 a b) (p10702 a b) (p26127 a b)
theorem p29646 : (c6506 a b) = (c3135 a b) := tc_sym (p29645 a b)
theorem p29647 : (c2822 a b) = (c3447 a b) := tc_sym (p29643 a b)
theorem p29648 : (c2822 a b) * TCGen.eval a b TCGen.b = (c1243 a b) := tc_cong a b (p29647 a b) (p11111 a b) rfl
theorem p29649 : (c1243 a b) * TCGen.eval a b TCGen.B = (c2822 a b) := tc_inv a b (p29648 a b)
theorem p29650 : (c3135 a b) = (c6506 a b) := tc_sym (p29646 a b)
theorem p29651 : (c3136 a b) = (c6507 a b) := tc_col a b (p29650 a b) (p10243 a b) (p26129 a b)
theorem p29652 : (c6507 a b) = (c3136 a b) := tc_sym (p29651 a b)
theorem p29653 : (c3136 a b) = (c6507 a b) := tc_sym (p29652 a b)
theorem p29654 : (c3136 a b) * TCGen.eval a b TCGen.a = (c5226 a b) := tc_cong a b (p29653 a b) (p26131 a b) rfl
theorem p29655 : (c5226 a b) * TCGen.eval a b TCGen.A = (c3136 a b) := tc_inv a b (p29654 a b)
theorem p29656 : (c6561 a b) * TCGen.eval a b TCGen.B = (c7126 a b) := rfl
theorem p29657 : (c7126 a b) * TCGen.eval a b TCGen.b = (c6561 a b) := tc_inv a b (p29656 a b)
theorem p29658 : (c7126 a b) * TCGen.eval a b TCGen.B = (c7124 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19564 a b)) (p9770 a b)) (p20706 a b)) (p28662 a b)) (p4341 a b)) (p26295 a b)) (p29656 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19310 a b)) (p19266 a b)) (p2808 a b)) (p2990 a b)) (p2988 a b)) (p20513 a b)) (p27249 a b)) (p29549 a b)) rfl
theorem p29659 : (c7124 a b) * TCGen.eval a b TCGen.b = (c7126 a b) := tc_inv a b (p29658 a b)
theorem p29660 : (c574 a b) * TCGen.eval a b TCGen.a = (c7127 a b) := rfl
theorem p29661 : (c7127 a b) * TCGen.eval a b TCGen.A = (c574 a b) := tc_inv a b (p29660 a b)
theorem p29662 : (c7127 a b) * TCGen.eval a b TCGen.B = (c7128 a b) := rfl
theorem p29663 : (c7128 a b) * TCGen.eval a b TCGen.b = (c7127 a b) := tc_inv a b (p29662 a b)
theorem p29664 : (c7128 a b) * TCGen.eval a b TCGen.a = (c7129 a b) := rfl
theorem p29665 : (c7129 a b) * TCGen.eval a b TCGen.A = (c7128 a b) := tc_inv a b (p29664 a b)
theorem p29666 : (c7129 a b) * TCGen.eval a b TCGen.b = (c7130 a b) := rfl
theorem p29667 : (c7130 a b) * TCGen.eval a b TCGen.B = (c7129 a b) := tc_inv a b (p29666 a b)
theorem p29668 : (c7130 a b) * TCGen.eval a b TCGen.a = (c3259 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19564 a b)) (p19545 a b)) (p19514 a b)) (p3930 a b)) (p1667 a b)) (p1669 a b)) (p29660 a b)) (p29662 a b)) (p29664 a b)) (p29666 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19310 a b)) (p28467 a b)) (p10839 a b)) (p9831 a b)) (p10593 a b)) rfl
theorem p29669 : (c3259 a b) * TCGen.eval a b TCGen.A = (c7130 a b) := tc_inv a b (p29668 a b)
theorem p29670 : (c6627 a b) * TCGen.eval a b TCGen.b = (c3875 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p19564 a b)) (p19545 a b)) (p3742 a b)) (p29596 a b)) (p11098 a b)) (p29603 a b)) (p29599 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c224 a b)) (p575 a b)) (p19596 a b)) (p19601 a b)) (p18222 a b)) (p5251 a b)) (p18549 a b)) (p18066 a b)) (p12814 a b)) rfl
theorem p29671 : (c3875 a b) * TCGen.eval a b TCGen.B = (c6627 a b) := tc_inv a b (p29670 a b)
theorem p29672 : (c6473 a b) * TCGen.eval a b TCGen.a = (c7131 a b) := rfl
theorem p29674 : (c7131 a b) * TCGen.eval a b TCGen.B = (c7132 a b) := rfl
theorem p29676 : (c7132 a b) * TCGen.eval a b TCGen.a = (c7133 a b) := rfl
theorem p29678 : (c7133 a b) * TCGen.eval a b TCGen.a = (c5238 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c225 a b)) (p577 a b)) (p19564 a b)) (p9770 a b)) (p20706 a b)) (p29584 a b)) (p29580 a b)) (p29672 a b)) (p29674 a b)) (p29676 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c225 a b)) (p2168 a b)) (p4559 a b)) (p29318 a b)) (p28508 a b)) (p11777 a b)) (p28539 a b)) rfl
theorem p29680 : (c5569 a b) * TCGen.eval a b TCGen.a = (c7134 a b) := rfl
theorem p29681 : (c7134 a b) * TCGen.eval a b TCGen.A = (c5569 a b) := tc_inv a b (p29680 a b)
theorem p29682 : (c7134 a b) * TCGen.eval a b TCGen.a = (c7135 a b) := rfl
theorem p29683 : (c7135 a b) * TCGen.eval a b TCGen.A = (c7134 a b) := tc_inv a b (p29682 a b)

end BurnsideFiniteness.B24
