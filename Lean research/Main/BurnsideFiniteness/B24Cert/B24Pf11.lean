import CoreGroup
import Exp4
import Exp4TCCore
import B24Defs4
import B24Pf10

namespace BurnsideFiniteness.B24
set_option autoImplicit false
universe u
variable {G : Type u} [Exp4Group G] (a b : G)

theorem p36329 : (c2122 a b) = (c6169 a b) := tc_sym (p36303 a b)
theorem p36330 : (c6102 a b) = (c6170 a b) := tc_col a b (p36329 a b) (p24367 a b) (p24547 a b)
theorem p36331 : (c6170 a b) = (c6102 a b) := tc_sym (p36330 a b)
theorem p36332 : (c2308 a b) = (c5445 a b) := tc_sym (p36306 a b)
theorem p36333 : (c2308 a b) * TCGen.eval a b TCGen.a = (c1460 a b) := tc_cong a b (p36332 a b) (p31534 a b) rfl
theorem p36334 : (c1460 a b) * TCGen.eval a b TCGen.A = (c2308 a b) := tc_inv a b (p36333 a b)
theorem p36335 : (c2308 a b) = (c5445 a b) := tc_sym (p36306 a b)
theorem p36336 : (c2307 a b) = (c1462 a b) := tc_col a b (p36335 a b) (p7311 a b) (p21086 a b)
theorem p36337 : (c1462 a b) = (c2307 a b) := tc_sym (p36336 a b)
theorem p36338 : (c2307 a b) = (c1462 a b) := tc_sym (p36337 a b)
theorem p36339 : (c2883 a b) = (c2897 a b) := tc_sym (p36310 a b)
theorem p36340 : (c2883 a b) * TCGen.eval a b TCGen.a = (c2898 a b) := tc_cong a b (p36339 a b) (p9543 a b) rfl
theorem p36341 : (c2898 a b) * TCGen.eval a b TCGen.A = (c2883 a b) := tc_inv a b (p36340 a b)
theorem p36342 : (c2883 a b) = (c2897 a b) := tc_sym (p36310 a b)
theorem p36343 : (c2607 a b) = (c2896 a b) := tc_col a b (p36342 a b) (p9473 a b) (p9542 a b)
theorem p36344 : (c2896 a b) = (c2607 a b) := tc_sym (p36343 a b)
theorem p36345 : (c3510 a b) = (c4914 a b) := tc_sym (p36316 a b)
theorem p36346 : (c3516 a b) = (c4913 a b) := tc_col a b (p36345 a b) (p22128 a b) (p16800 a b)
theorem p36347 : (c4913 a b) = (c3516 a b) := tc_sym (p36346 a b)
theorem p36348 : (c769 a b) = (c7501 a b) := tc_sym (p36322 a b)
theorem p36349 : (c778 a b) = (c7500 a b) := tc_col a b (p36348 a b) (p2370 a b) (p33187 a b)
theorem p36350 : (c7500 a b) = (c778 a b) := tc_sym (p36349 a b)
theorem p36351 : (c470 a b) = (c6672 a b) := tc_sym (p36325 a b)
theorem p36352 : (c2241 a b) = (c6670 a b) := tc_col a b (p36351 a b) (p7102 a b) (p26642 a b)
theorem p36353 : (c6670 a b) = (c2241 a b) := tc_sym (p36352 a b)
theorem p36354 : (c470 a b) = (c6672 a b) := tc_sym (p36325 a b)
theorem p36355 : (c369 a b) = (c6608 a b) := tc_col a b (p36354 a b) (p1277 a b) (p26656 a b)
theorem p36356 : (c6608 a b) = (c369 a b) := tc_sym (p36355 a b)
theorem p36357 : (c6032 a b) = (c6078 a b) := tc_sym (p36328 a b)
theorem p36358 : (c6032 a b) * TCGen.eval a b TCGen.A = (c5735 a b) := tc_cong a b (p36357 a b) (p24298 a b) rfl
theorem p36360 : (c6032 a b) = (c6078 a b) := tc_sym (p36328 a b)
theorem p36361 : (c6031 a b) = (c6001 a b) := tc_col a b (p36360 a b) (p24179 a b) (p24299 a b)
theorem p36362 : (c6001 a b) = (c6031 a b) := tc_sym (p36361 a b)
theorem p36363 : (c6031 a b) = (c6001 a b) := tc_sym (p36362 a b)
theorem p36364 : (c6032 a b) = (c6078 a b) := tc_sym (p36328 a b)
theorem p36365 : (c6032 a b) * TCGen.eval a b TCGen.B = (c6095 a b) := tc_cong a b (p36364 a b) (p24351 a b) rfl
theorem p36366 : (c6095 a b) * TCGen.eval a b TCGen.b = (c6032 a b) := tc_inv a b (p36365 a b)
theorem p36367 : (c6102 a b) = (c6170 a b) := tc_sym (p36331 a b)
theorem p36368 : (c6102 a b) * TCGen.eval a b TCGen.a = (c4722 a b) := tc_cong a b (p36367 a b) (p25215 a b) rfl
theorem p36369 : (c4722 a b) * TCGen.eval a b TCGen.A = (c6102 a b) := tc_inv a b (p36368 a b)
theorem p36370 : (c1462 a b) = (c2307 a b) := tc_sym (p36338 a b)
theorem p36371 : (c1462 a b) * TCGen.eval a b TCGen.a = (c2308 a b) := tc_cong a b (p36370 a b) (p7310 a b) rfl
theorem p36372 : (c2308 a b) * TCGen.eval a b TCGen.A = (c1462 a b) := tc_inv a b (p36371 a b)
theorem p36373 : (c1462 a b) = (c2307 a b) := tc_sym (p36338 a b)
theorem p36374 : (c1461 a b) = (c5596 a b) := tc_col a b (p36373 a b) (p4373 a b) (p21859 a b)
theorem p36375 : (c5596 a b) = (c1461 a b) := tc_sym (p36374 a b)
theorem p36376 : (c1462 a b) = (c2307 a b) := tc_sym (p36338 a b)
theorem p36377 : (c1462 a b) * TCGen.eval a b TCGen.B = (c2306 a b) := tc_cong a b (p36376 a b) (p7309 a b) rfl
theorem p36378 : (c2306 a b) * TCGen.eval a b TCGen.b = (c1462 a b) := tc_inv a b (p36377 a b)
theorem p36379 : (c2607 a b) = (c2896 a b) := tc_sym (p36344 a b)
theorem p36380 : (c1452 a b) = (c2895 a b) := tc_col a b (p36379 a b) (p28762 a b) (p9540 a b)
theorem p36381 : (c2895 a b) = (c1452 a b) := tc_sym (p36380 a b)
theorem p36382 : (c3516 a b) = (c4913 a b) := tc_sym (p36347 a b)
theorem p36383 : (c3517 a b) = (c4827 a b) := tc_col a b (p36382 a b) (p11401 a b) (p16798 a b)
theorem p36384 : (c4827 a b) = (c3517 a b) := tc_sym (p36383 a b)
theorem p36385 : (c3516 a b) = (c4913 a b) := tc_sym (p36347 a b)
theorem p36386 : (c3516 a b) * TCGen.eval a b TCGen.B = (c4935 a b) := tc_cong a b (p36385 a b) (p16847 a b) rfl
theorem p36387 : (c4935 a b) * TCGen.eval a b TCGen.b = (c3516 a b) := tc_inv a b (p36386 a b)
theorem p36388 : (c778 a b) = (c7500 a b) := tc_sym (p36350 a b)
theorem p36389 : (c3613 a b) = (c7486 a b) := tc_col a b (p36388 a b) (p34092 a b) (p33185 a b)
theorem p36390 : (c7486 a b) = (c3613 a b) := tc_sym (p36389 a b)
theorem p36394 : (c2241 a b) = (c6670 a b) := tc_sym (p36353 a b)
theorem p36395 : (c2321 a b) = (c6585 a b) := tc_col a b (p36394 a b) (p7345 a b) (p26638 a b)
theorem p36396 : (c6585 a b) = (c2321 a b) := tc_sym (p36395 a b)
theorem p36397 : (c369 a b) = (c6608 a b) := tc_sym (p36356 a b)
theorem p36398 : (c370 a b) = (c6590 a b) := tc_col a b (p36397 a b) (p960 a b) (p26465 a b)
theorem p36399 : (c6590 a b) = (c370 a b) := tc_sym (p36398 a b)
theorem p36403 : (c369 a b) = (c6608 a b) := tc_sym (p36356 a b)
theorem p36404 : (c368 a b) = (c6690 a b) := tc_col a b (p36403 a b) (p959 a b) (p26693 a b)
theorem p36405 : (c6690 a b) = (c368 a b) := tc_sym (p36404 a b)
theorem p36406 : (c6001 a b) = (c6031 a b) := tc_sym (p36363 a b)
theorem p36407 : (c6001 a b) * TCGen.eval a b TCGen.A = (c6030 a b) := tc_cong a b (p36406 a b) (p24177 a b) rfl
theorem p36409 : (c6001 a b) = (c6031 a b) := tc_sym (p36363 a b)
theorem p36410 : (c6001 a b) * TCGen.eval a b TCGen.B = (c6032 a b) := tc_cong a b (p36409 a b) (p24178 a b) rfl
theorem p36411 : (c6032 a b) * TCGen.eval a b TCGen.b = (c6001 a b) := tc_inv a b (p36410 a b)
theorem p36412 : (c1461 a b) = (c5596 a b) := tc_sym (p36375 a b)
theorem p36413 : (c1460 a b) = (c7359 a b) := tc_col a b (p36412 a b) (p4371 a b) (p32218 a b)
theorem p36414 : (c7359 a b) = (c1460 a b) := tc_sym (p36413 a b)
theorem p36415 : (c1461 a b) = (c5596 a b) := tc_sym (p36375 a b)
theorem p36416 : (c1461 a b) * TCGen.eval a b TCGen.B = (c734 a b) := tc_cong a b (p36415 a b) (p21857 a b) rfl
theorem p36417 : (c734 a b) * TCGen.eval a b TCGen.b = (c1461 a b) := tc_inv a b (p36416 a b)
theorem p36418 : (c1452 a b) = (c2895 a b) := tc_sym (p36381 a b)
theorem p36419 : (c1453 a b) = (c2709 a b) := tc_col a b (p36418 a b) (p4348 a b) (p9538 a b)
theorem p36420 : (c2709 a b) = (c1453 a b) := tc_sym (p36419 a b)
theorem p36421 : (c3517 a b) = (c4827 a b) := tc_sym (p36384 a b)
theorem p36422 : (c3517 a b) * TCGen.eval a b TCGen.a = (c1443 a b) := tc_cong a b (p36421 a b) (p22644 a b) rfl
theorem p36423 : (c1443 a b) * TCGen.eval a b TCGen.A = (c3517 a b) := tc_inv a b (p36422 a b)
theorem p36424 : (c3517 a b) = (c4827 a b) := tc_sym (p36384 a b)
theorem p36425 : (c3518 a b) = (c2939 a b) := tc_col a b (p36424 a b) (p11403 a b) (p16576 a b)
theorem p36426 : (c2939 a b) = (c3518 a b) := tc_sym (p36425 a b)
theorem p36427 : (c3518 a b) = (c2939 a b) := tc_sym (p36426 a b)
theorem p36428 : (c3517 a b) = (c4827 a b) := tc_sym (p36384 a b)
theorem p36429 : (c3517 a b) * TCGen.eval a b TCGen.b = (c4840 a b) := tc_cong a b (p36428 a b) (p16609 a b) rfl
theorem p36430 : (c4840 a b) * TCGen.eval a b TCGen.B = (c3517 a b) := tc_inv a b (p36429 a b)
theorem p36431 : (c3613 a b) = (c7486 a b) := tc_sym (p36390 a b)
theorem p36432 : (c3613 a b) * TCGen.eval a b TCGen.A = (c7484 a b) := tc_cong a b (p36431 a b) (p33151 a b) rfl
theorem p36433 : (c7484 a b) * TCGen.eval a b TCGen.a = (c3613 a b) := tc_inv a b (p36432 a b)
theorem p36434 : (c3613 a b) = (c7486 a b) := tc_sym (p36390 a b)
theorem p36435 : (c3613 a b) * TCGen.eval a b TCGen.b = (c7583 a b) := tc_cong a b (p36434 a b) (p33420 a b) rfl
theorem p36436 : (c7583 a b) * TCGen.eval a b TCGen.B = (c3613 a b) := tc_inv a b (p36435 a b)
theorem p36437 : (c3613 a b) = (c7486 a b) := tc_sym (p36390 a b)
theorem p36438 : (c3612 a b) = (c4445 a b) := tc_col a b (p36437 a b) (p11742 a b) (p34853 a b)
theorem p36439 : (c4445 a b) = (c3612 a b) := tc_sym (p36438 a b)
theorem p36440 : (c2321 a b) = (c6585 a b) := tc_sym (p36396 a b)
theorem p36441 : (c2321 a b) * TCGen.eval a b TCGen.a = (c836 a b) := tc_cong a b (p36440 a b) (p26462 a b) rfl
theorem p36442 : (c836 a b) * TCGen.eval a b TCGen.A = (c2321 a b) := tc_inv a b (p36441 a b)
theorem p36443 : (c2321 a b) = (c6585 a b) := tc_sym (p36396 a b)
theorem p36444 : (c2393 a b) = (c6479 a b) := tc_col a b (p36443 a b) (p7671 a b) (p26352 a b)
theorem p36445 : (c6479 a b) = (c2393 a b) := tc_sym (p36444 a b)
theorem p36446 : (c370 a b) = (c6590 a b) := tc_sym (p36399 a b)
theorem p36447 : (c5274 a b) = (c6591 a b) := tc_col a b (p36446 a b) (p19879 a b) (p26392 a b)
theorem p36448 : (c6591 a b) = (c5274 a b) := tc_sym (p36447 a b)
theorem p36449 : (c370 a b) = (c6590 a b) := tc_sym (p36399 a b)
theorem p36450 : (c3312 a b) = (c6611 a b) := tc_col a b (p36449 a b) (p19912 a b) (p26472 a b)
theorem p36451 : (c6611 a b) = (c3312 a b) := tc_sym (p36450 a b)
theorem p36452 : (c370 a b) = (c6590 a b) := tc_sym (p36399 a b)
theorem p36453 : (c371 a b) = (c6481 a b) := tc_col a b (p36452 a b) (p962 a b) (p26391 a b)
theorem p36454 : (c6481 a b) = (c371 a b) := tc_sym (p36453 a b)
theorem p36455 : (c368 a b) = (c6690 a b) := tc_sym (p36405 a b)
theorem p36456 : (c428 a b) = (c6691 a b) := tc_col a b (p36455 a b) (p7804 a b) (p26695 a b)
theorem p36457 : (c6691 a b) = (c428 a b) := tc_sym (p36456 a b)
theorem p36458 : (c1460 a b) = (c7359 a b) := tc_sym (p36414 a b)
theorem p36459 : (c4363 a b) = (c7360 a b) := tc_col a b (p36458 a b) (p28429 a b) (p32220 a b)
theorem p36460 : (c7360 a b) = (c4363 a b) := tc_sym (p36459 a b)
theorem p36461 : (c1453 a b) = (c2709 a b) := tc_sym (p36420 a b)
theorem p36462 : (c2849 a b) = (c2390 a b) := tc_col a b (p36461 a b) (p28792 a b) (p9004 a b)
theorem p36463 : (c2390 a b) = (c2849 a b) := tc_sym (p36462 a b)
theorem p36464 : (c2849 a b) = (c2390 a b) := tc_sym (p36463 a b)
theorem p36465 : (c1453 a b) = (c2709 a b) := tc_sym (p36420 a b)
theorem p36466 : (c2811 a b) = (c2710 a b) := tc_col a b (p36465 a b) (p28795 a b) (p9005 a b)
theorem p36467 : (c2710 a b) = (c2811 a b) := tc_sym (p36466 a b)
theorem p36468 : (c2811 a b) = (c2710 a b) := tc_sym (p36467 a b)
theorem p36469 : (c1453 a b) = (c2709 a b) := tc_sym (p36420 a b)
theorem p36470 : (c1454 a b) = (c2718 a b) := tc_col a b (p36469 a b) (p4350 a b) (p9025 a b)
theorem p36471 : (c2718 a b) = (c1454 a b) := tc_sym (p36470 a b)
theorem p36472 : (c2939 a b) = (c3518 a b) := tc_sym (p36427 a b)
theorem p36473 : (c2939 a b) * TCGen.eval a b TCGen.a = (c3517 a b) := tc_cong a b (p36472 a b) (p11404 a b) rfl
theorem p36474 : (c3517 a b) * TCGen.eval a b TCGen.A = (c2939 a b) := tc_inv a b (p36473 a b)
theorem p36475 : (c2939 a b) = (c3518 a b) := tc_sym (p36427 a b)
theorem p36476 : (c2873 a b) = (c3519 a b) := tc_col a b (p36475 a b) (p9641 a b) (p11405 a b)
theorem p36477 : (c3519 a b) = (c2873 a b) := tc_sym (p36476 a b)
theorem p36478 : (c3612 a b) = (c4445 a b) := tc_sym (p36439 a b)
theorem p36479 : (c3612 a b) * TCGen.eval a b TCGen.a = (c3515 a b) := tc_cong a b (p36478 a b) (p34846 a b) rfl
theorem p36480 : (c3515 a b) * TCGen.eval a b TCGen.A = (c3612 a b) := tc_inv a b (p36479 a b)
theorem p36481 : (c3612 a b) = (c4445 a b) := tc_sym (p36439 a b)
theorem p36482 : (c3611 a b) = (c4406 a b) := tc_col a b (p36481 a b) (p11740 a b) (p34849 a b)
theorem p36483 : (c4406 a b) = (c3611 a b) := tc_sym (p36482 a b)
theorem p36484 : (c3612 a b) = (c4445 a b) := tc_sym (p36439 a b)
theorem p36485 : (c3612 a b) * TCGen.eval a b TCGen.B = (c7503 a b) := tc_cong a b (p36484 a b) (p34855 a b) rfl
theorem p36486 : (c7503 a b) * TCGen.eval a b TCGen.b = (c3612 a b) := tc_inv a b (p36485 a b)
theorem p36487 : (c2393 a b) = (c6479 a b) := tc_sym (p36445 a b)
theorem p36488 : (c2393 a b) * TCGen.eval a b TCGen.A = (c837 a b) := tc_cong a b (p36487 a b) (p26056 a b) rfl
theorem p36489 : (c837 a b) * TCGen.eval a b TCGen.a = (c2393 a b) := tc_inv a b (p36488 a b)
theorem p36490 : (c2393 a b) = (c6479 a b) := tc_sym (p36445 a b)
theorem p36491 : (c2393 a b) * TCGen.eval a b TCGen.b = (c6456 a b) := tc_cong a b (p36490 a b) (p26070 a b) rfl
theorem p36492 : (c6456 a b) * TCGen.eval a b TCGen.B = (c2393 a b) := tc_inv a b (p36491 a b)
theorem p36493 : (c2393 a b) = (c6479 a b) := tc_sym (p36445 a b)
theorem p36494 : (c2392 a b) = (c6587 a b) := tc_col a b (p36493 a b) (p7669 a b) (p26357 a b)
theorem p36495 : (c6587 a b) = (c2392 a b) := tc_sym (p36494 a b)
theorem p36496 : (c5274 a b) = (c6591 a b) := tc_sym (p36448 a b)
theorem p36497 : (c5274 a b) * TCGen.eval a b TCGen.a = (c6592 a b) := tc_cong a b (p36496 a b) (p26394 a b) rfl
theorem p36498 : (c6592 a b) * TCGen.eval a b TCGen.A = (c5274 a b) := tc_inv a b (p36497 a b)
theorem p36499 : (c5274 a b) = (c6591 a b) := tc_sym (p36448 a b)
theorem p36500 : (c5275 a b) = (c6609 a b) := tc_col a b (p36499 a b) (p19881 a b) (p26466 a b)
theorem p36501 : (c6609 a b) = (c5275 a b) := tc_sym (p36500 a b)
theorem p36502 : (c5274 a b) = (c6591 a b) := tc_sym (p36448 a b)
theorem p36503 : (c5274 a b) * TCGen.eval a b TCGen.B = (c6678 a b) := tc_cong a b (p36502 a b) (p26665 a b) rfl
theorem p36504 : (c6678 a b) * TCGen.eval a b TCGen.b = (c5274 a b) := tc_inv a b (p36503 a b)
theorem p36505 : (c3312 a b) = (c6611 a b) := tc_sym (p36451 a b)
theorem p36506 : (c2487 a b) = (c6612 a b) := tc_col a b (p36505 a b) (p10727 a b) (p26474 a b)
theorem p36507 : (c6612 a b) = (c2487 a b) := tc_sym (p36506 a b)
theorem p36511 : (c3312 a b) = (c6611 a b) := tc_sym (p36451 a b)
theorem p36512 : (c3311 a b) = (c6523 a b) := tc_col a b (p36511 a b) (p10726 a b) (p26581 a b)
theorem p36513 : (c6523 a b) = (c3311 a b) := tc_sym (p36512 a b)
theorem p36514 : (c371 a b) = (c6481 a b) := tc_sym (p36454 a b)
theorem p36515 : (c372 a b) = (c6456 a b) := tc_col a b (p36514 a b) (p964 a b) (p26067 a b)
theorem p36516 : (c6456 a b) = (c372 a b) := tc_sym (p36515 a b)
theorem p36517 : (c371 a b) = (c6481 a b) := tc_sym (p36454 a b)
theorem p36518 : (c371 a b) * TCGen.eval a b TCGen.A = (c206 a b) := tc_cong a b (p36517 a b) (p26376 a b) rfl
theorem p36519 : (c206 a b) * TCGen.eval a b TCGen.a = (c371 a b) := tc_inv a b (p36518 a b)
theorem p36520 : (c428 a b) = (c6691 a b) := tc_sym (p36457 a b)
theorem p36521 : (c3201 a b) = (c6692 a b) := tc_col a b (p36520 a b) (p10449 a b) (p26697 a b)
theorem p36522 : (c6692 a b) = (c3201 a b) := tc_sym (p36521 a b)
theorem p36523 : (c4363 a b) = (c7360 a b) := tc_sym (p36460 a b)
theorem p36524 : (c4363 a b) * TCGen.eval a b TCGen.a = (c7361 a b) := tc_cong a b (p36523 a b) (p32222 a b) rfl
theorem p36525 : (c7361 a b) * TCGen.eval a b TCGen.A = (c4363 a b) := tc_inv a b (p36524 a b)
theorem p36526 : (c2390 a b) = (c2849 a b) := tc_sym (p36464 a b)
theorem p36527 : (c2390 a b) * TCGen.eval a b TCGen.a = (c1453 a b) := tc_cong a b (p36526 a b) (p28793 a b) rfl
theorem p36528 : (c1453 a b) * TCGen.eval a b TCGen.A = (c2390 a b) := tc_inv a b (p36527 a b)
theorem p36529 : (c2390 a b) = (c2849 a b) := tc_sym (p36464 a b)
theorem p36530 : (c2302 a b) = (c2848 a b) := tc_col a b (p36529 a b) (p9722 a b) (p9389 a b)
theorem p36531 : (c2848 a b) = (c2302 a b) := tc_sym (p36530 a b)
theorem p36532 : (c2710 a b) = (c2811 a b) := tc_sym (p36468 a b)
theorem p36533 : (c2710 a b) * TCGen.eval a b TCGen.A = (c2837 a b) := tc_cong a b (p36532 a b) (p9337 a b) rfl
theorem p36534 : (c2837 a b) * TCGen.eval a b TCGen.a = (c2710 a b) := tc_inv a b (p36533 a b)
theorem p36535 : (c2710 a b) = (c2811 a b) := tc_sym (p36468 a b)
theorem p36536 : (c2711 a b) = (c2810 a b) := tc_col a b (p36535 a b) (p9007 a b) (p9269 a b)
theorem p36537 : (c2810 a b) = (c2711 a b) := tc_sym (p36536 a b)
theorem p36538 : (c2710 a b) = (c2811 a b) := tc_sym (p36468 a b)
theorem p36539 : (c2710 a b) * TCGen.eval a b TCGen.B = (c1453 a b) := tc_cong a b (p36538 a b) (p28796 a b) rfl
theorem p36540 : (c1453 a b) * TCGen.eval a b TCGen.b = (c2710 a b) := tc_inv a b (p36539 a b)
theorem p36541 : (c1454 a b) = (c2718 a b) := tc_sym (p36471 a b)
theorem p36542 : (c2804 a b) = (c2719 a b) := tc_col a b (p36541 a b) (p28825 a b) (p9027 a b)
theorem p36543 : (c2719 a b) = (c2804 a b) := tc_sym (p36542 a b)
theorem p36544 : (c2804 a b) = (c2719 a b) := tc_sym (p36543 a b)
theorem p36545 : (c2873 a b) = (c3519 a b) := tc_sym (p36477 a b)
theorem p36546 : (c2874 a b) = (c3520 a b) := tc_col a b (p36545 a b) (p9450 a b) (p11407 a b)
theorem p36547 : (c3520 a b) = (c2874 a b) := tc_sym (p36546 a b)
theorem p36548 : (c3611 a b) = (c4406 a b) := tc_sym (p36483 a b)
theorem p36549 : (c3611 a b) * TCGen.eval a b TCGen.A = (c2695 a b) := tc_cong a b (p36548 a b) (p34790 a b) rfl
theorem p36550 : (c2695 a b) * TCGen.eval a b TCGen.a = (c3611 a b) := tc_inv a b (p36549 a b)
theorem p36551 : (c3611 a b) = (c4406 a b) := tc_sym (p36483 a b)
theorem p36552 : (c3610 a b) = (c4407 a b) := tc_col a b (p36551 a b) (p11738 a b) (p15062 a b)
theorem p36553 : (c4407 a b) = (c3610 a b) := tc_sym (p36552 a b)
theorem p36554 : (c3611 a b) = (c4406 a b) := tc_sym (p36483 a b)
theorem p36555 : (c3611 a b) * TCGen.eval a b TCGen.B = (c3726 a b) := tc_cong a b (p36554 a b) (p32000 a b) rfl
theorem p36556 : (c3726 a b) * TCGen.eval a b TCGen.b = (c3611 a b) := tc_inv a b (p36555 a b)
theorem p36557 : (c2392 a b) = (c6587 a b) := tc_sym (p36495 a b)
theorem p36558 : (c2392 a b) * TCGen.eval a b TCGen.a = (c6675 a b) := tc_cong a b (p36557 a b) (p26657 a b) rfl
theorem p36559 : (c6675 a b) * TCGen.eval a b TCGen.A = (c2392 a b) := tc_inv a b (p36558 a b)
theorem p36560 : (c5275 a b) = (c6609 a b) := tc_sym (p36501 a b)
theorem p36561 : (c5276 a b) = (c6567 a b) := tc_col a b (p36560 a b) (p19883 a b) (p26470 a b)
theorem p36562 : (c6567 a b) = (c5276 a b) := tc_sym (p36561 a b)
theorem p36563 : (c5275 a b) = (c6609 a b) := tc_sym (p36501 a b)
theorem p36564 : (c5275 a b) * TCGen.eval a b TCGen.A = (c6610 a b) := tc_cong a b (p36563 a b) (p26468 a b) rfl
theorem p36565 : (c6610 a b) * TCGen.eval a b TCGen.a = (c5275 a b) := tc_inv a b (p36564 a b)
theorem p36566 : (c5275 a b) = (c6609 a b) := tc_sym (p36501 a b)
theorem p36567 : (c5275 a b) * TCGen.eval a b TCGen.b = (c6699 a b) := tc_cong a b (p36566 a b) (p26842 a b) rfl
theorem p36568 : (c6699 a b) * TCGen.eval a b TCGen.B = (c5275 a b) := tc_inv a b (p36567 a b)
theorem p36569 : (c2487 a b) = (c6612 a b) := tc_sym (p36507 a b)
theorem p36570 : (c3283 a b) = (c6613 a b) := tc_col a b (p36569 a b) (p10651 a b) (p26476 a b)
theorem p36571 : (c6613 a b) = (c3283 a b) := tc_sym (p36570 a b)
theorem p36572 : (c2487 a b) = (c6612 a b) := tc_sym (p36507 a b)
theorem p36573 : (c411 a b) = (c6651 a b) := tc_col a b (p36572 a b) (p8151 a b) (p26589 a b)
theorem p36574 : (c6651 a b) = (c411 a b) := tc_sym (p36573 a b)
theorem p36575 : (c2487 a b) = (c6612 a b) := tc_sym (p36507 a b)
theorem p36576 : (c2486 a b) = (c6653 a b) := tc_col a b (p36575 a b) (p8150 a b) (p26595 a b)
theorem p36577 : (c6653 a b) = (c2486 a b) := tc_sym (p36576 a b)
theorem p36578 : (c3311 a b) = (c6523 a b) := tc_sym (p36513 a b)
theorem p36579 : (c3311 a b) * TCGen.eval a b TCGen.a = (c5589 a b) := tc_cong a b (p36578 a b) (p26402 a b) rfl
theorem p36580 : (c5589 a b) * TCGen.eval a b TCGen.A = (c3311 a b) := tc_inv a b (p36579 a b)
theorem p36581 : (c3311 a b) = (c6523 a b) := tc_sym (p36513 a b)
theorem p36582 : (c3310 a b) = (c6522 a b) := tc_col a b (p36581 a b) (p10724 a b) (p26169 a b)
theorem p36583 : (c6522 a b) = (c3310 a b) := tc_sym (p36582 a b)
theorem p36584 : (c372 a b) = (c6456 a b) := tc_sym (p36516 a b)
theorem p36585 : (c372 a b) * TCGen.eval a b TCGen.a = (c205 a b) := tc_cong a b (p36584 a b) (p25915 a b) rfl
theorem p36586 : (c205 a b) * TCGen.eval a b TCGen.A = (c372 a b) := tc_inv a b (p36585 a b)
theorem p36587 : (c372 a b) = (c6456 a b) := tc_sym (p36516 a b)
theorem p36588 : (c373 a b) = (c6455 a b) := tc_col a b (p36587 a b) (p966 a b) (p25914 a b)
theorem p36589 : (c6455 a b) = (c373 a b) := tc_sym (p36588 a b)
theorem p36590 : (c372 a b) = (c6456 a b) := tc_sym (p36516 a b)
theorem p36591 : (c372 a b) * TCGen.eval a b TCGen.B = (c2393 a b) := tc_cong a b (p36590 a b) (p36492 a b) rfl
theorem p36592 : (c2393 a b) * TCGen.eval a b TCGen.b = (c372 a b) := tc_inv a b (p36591 a b)
theorem p36593 : (c3201 a b) = (c6692 a b) := tc_sym (p36522 a b)
theorem p36594 : (c3900 a b) = (c6693 a b) := tc_col a b (p36593 a b) (p12873 a b) (p26699 a b)
theorem p36595 : (c6693 a b) = (c3900 a b) := tc_sym (p36594 a b)
theorem p36596 : (c2302 a b) = (c2848 a b) := tc_sym (p36531 a b)
theorem p36597 : (c2964 a b) = (c2847 a b) := tc_col a b (p36596 a b) (p9715 a b) (p9387 a b)
theorem p36598 : (c2847 a b) = (c2964 a b) := tc_sym (p36597 a b)
theorem p36599 : (c2964 a b) = (c2847 a b) := tc_sym (p36598 a b)
theorem p36600 : (c2711 a b) = (c2810 a b) := tc_sym (p36537 a b)
theorem p36601 : (c2711 a b) * TCGen.eval a b TCGen.A = (c2809 a b) := tc_cong a b (p36600 a b) (p9267 a b) rfl
theorem p36602 : (c2809 a b) * TCGen.eval a b TCGen.a = (c2711 a b) := tc_inv a b (p36601 a b)
theorem p36603 : (c2719 a b) = (c2804 a b) := tc_sym (p36544 a b)
theorem p36604 : (c2719 a b) * TCGen.eval a b TCGen.A = (c2803 a b) := tc_cong a b (p36603 a b) (p9253 a b) rfl
theorem p36605 : (c2803 a b) * TCGen.eval a b TCGen.a = (c2719 a b) := tc_inv a b (p36604 a b)
theorem p36606 : (c2719 a b) = (c2804 a b) := tc_sym (p36544 a b)
theorem p36607 : (c2719 a b) * TCGen.eval a b TCGen.b = (c1454 a b) := tc_cong a b (p36606 a b) (p28826 a b) rfl
theorem p36609 : (c2874 a b) = (c3520 a b) := tc_sym (p36547 a b)
theorem p36610 : (c4845 a b) = (c3618 a b) := tc_col a b (p36609 a b) (p16629 a b) (p25876 a b)
theorem p36611 : (c3618 a b) = (c4845 a b) := tc_sym (p36610 a b)
theorem p36612 : (c4845 a b) = (c3618 a b) := tc_sym (p36611 a b)
theorem p36613 : (c2874 a b) = (c3520 a b) := tc_sym (p36547 a b)
theorem p36614 : (c2875 a b) = (c1331 a b) := tc_col a b (p36613 a b) (p9452 a b) (p11409 a b)
theorem p36615 : (c1331 a b) = (c2875 a b) := tc_sym (p36614 a b)
theorem p36616 : (c2875 a b) = (c1331 a b) := tc_sym (p36615 a b)
theorem p36617 : (c3610 a b) = (c4407 a b) := tc_sym (p36553 a b)
theorem p36618 : (c1864 a b) = (c5886 a b) := tc_col a b (p36617 a b) (p31825 a b) (p34837 a b)
theorem p36619 : (c5886 a b) = (c1864 a b) := tc_sym (p36618 a b)
theorem p36620 : (c3610 a b) = (c4407 a b) := tc_sym (p36553 a b)
theorem p36621 : (c6055 a b) = (c4408 a b) := tc_col a b (p36620 a b) (p31828 a b) (p15064 a b)
theorem p36622 : (c4408 a b) = (c6055 a b) := tc_sym (p36621 a b)
theorem p36623 : (c6055 a b) = (c4408 a b) := tc_sym (p36622 a b)
theorem p36624 : (c5276 a b) = (c6567 a b) := tc_sym (p36562 a b)
theorem p36625 : (c1925 a b) = (c6566 a b) := tc_col a b (p36624 a b) (p19885 a b) (p26308 a b)
theorem p36626 : (c6566 a b) = (c1925 a b) := tc_sym (p36625 a b)
theorem p36627 : (c5276 a b) = (c6567 a b) := tc_sym (p36562 a b)
theorem p36628 : (c5913 a b) = (c6531 a b) := tc_col a b (p36627 a b) (p23709 a b) (p26389 a b)
theorem p36629 : (c6531 a b) = (c5913 a b) := tc_sym (p36628 a b)
theorem p36630 : (c5276 a b) = (c6567 a b) := tc_sym (p36562 a b)
theorem p36631 : (c5276 a b) * TCGen.eval a b TCGen.B = (c2186 a b) := tc_cong a b (p36630 a b) (p26823 a b) rfl
theorem p36632 : (c2186 a b) * TCGen.eval a b TCGen.b = (c5276 a b) := tc_inv a b (p36631 a b)
theorem p36633 : (c3283 a b) = (c6613 a b) := tc_sym (p36571 a b)
theorem p36634 : (c3284 a b) = (c6614 a b) := tc_col a b (p36633 a b) (p10653 a b) (p26478 a b)
theorem p36635 : (c6614 a b) = (c3284 a b) := tc_sym (p36634 a b)
theorem p36636 : (c3283 a b) = (c6613 a b) := tc_sym (p36571 a b)
theorem p36637 : (c5273 a b) = (c6625 a b) := tc_col a b (p36636 a b) (p19849 a b) (p26587 a b)
theorem p36638 : (c6625 a b) = (c5273 a b) := tc_sym (p36637 a b)
theorem p36639 : (c411 a b) = (c6651 a b) := tc_sym (p36574 a b)
theorem p36640 : (c395 a b) = (c7185 a b) := tc_col a b (p36639 a b) (p1114 a b) (p30484 a b)
theorem p36641 : (c7185 a b) = (c395 a b) := tc_sym (p36640 a b)
theorem p36642 : (c411 a b) = (c6651 a b) := tc_sym (p36574 a b)
theorem p36643 : (c2489 a b) = (c3990 a b) := tc_col a b (p36642 a b) (p8158 a b) (p27116 a b)
theorem p36644 : (c3990 a b) = (c2489 a b) := tc_sym (p36643 a b)
theorem p36645 : (c2486 a b) = (c6653 a b) := tc_sym (p36577 a b)
theorem p36646 : (c2486 a b) * TCGen.eval a b TCGen.a = (c7180 a b) := tc_cong a b (p36645 a b) (p30472 a b) rfl
theorem p36647 : (c7180 a b) * TCGen.eval a b TCGen.A = (c2486 a b) := tc_inv a b (p36646 a b)
theorem p36648 : (c2486 a b) = (c6653 a b) := tc_sym (p36577 a b)
theorem p36649 : (c1882 a b) = (c7178 a b) := tc_col a b (p36648 a b) (p29230 a b) (p30471 a b)
theorem p36650 : (c7178 a b) = (c1882 a b) := tc_sym (p36649 a b)
theorem p36651 : (c3310 a b) = (c6522 a b) := tc_sym (p36583 a b)
theorem p36652 : (c3310 a b) * TCGen.eval a b TCGen.A = (c5590 a b) := tc_cong a b (p36651 a b) (p26167 a b) rfl
theorem p36653 : (c5590 a b) * TCGen.eval a b TCGen.a = (c3310 a b) := tc_inv a b (p36652 a b)
theorem p36654 : (c3310 a b) = (c6522 a b) := tc_sym (p36583 a b)
theorem p36655 : (c3309 a b) = (c6664 a b) := tc_col a b (p36654 a b) (p10722 a b) (p26624 a b)
theorem p36656 : (c6664 a b) = (c3309 a b) := tc_sym (p36655 a b)
theorem p36657 : (c373 a b) = (c6455 a b) := tc_sym (p36589 a b)
theorem p36658 : (c374 a b) = (c6454 a b) := tc_col a b (p36657 a b) (p968 a b) (p25912 a b)
theorem p36659 : (c6454 a b) = (c374 a b) := tc_sym (p36658 a b)
theorem p36660 : (c373 a b) = (c6455 a b) := tc_sym (p36589 a b)
theorem p36661 : (c373 a b) * TCGen.eval a b TCGen.A = (c6661 a b) := tc_cong a b (p36660 a b) (p26615 a b) rfl
theorem p36662 : (c6661 a b) * TCGen.eval a b TCGen.a = (c373 a b) := tc_inv a b (p36661 a b)
theorem p36663 : (c373 a b) = (c6455 a b) := tc_sym (p36589 a b)
theorem p36664 : (c373 a b) * TCGen.eval a b TCGen.b = (c6584 a b) := tc_cong a b (p36663 a b) (p26350 a b) rfl
theorem p36665 : (c6584 a b) * TCGen.eval a b TCGen.B = (c373 a b) := tc_inv a b (p36664 a b)
theorem p36666 : (c3900 a b) = (c6693 a b) := tc_sym (p36595 a b)
theorem p36667 : (c4849 a b) = (c3835 a b) := tc_col a b (p36666 a b) (p29491 a b) (p26701 a b)
theorem p36668 : (c3835 a b) = (c4849 a b) := tc_sym (p36667 a b)
theorem p36669 : (c4849 a b) = (c3835 a b) := tc_sym (p36668 a b)
theorem p36670 : (c2847 a b) = (c2964 a b) := tc_sym (p36599 a b)
theorem p36671 : (c2847 a b) * TCGen.eval a b TCGen.a = (c2302 a b) := tc_cong a b (p36670 a b) (p9716 a b) rfl
theorem p36672 : (c2302 a b) * TCGen.eval a b TCGen.A = (c2847 a b) := tc_inv a b (p36671 a b)
theorem p36673 : (c3618 a b) = (c4845 a b) := tc_sym (p36612 a b)
theorem p36674 : (c3618 a b) * TCGen.eval a b TCGen.A = (c2874 a b) := tc_cong a b (p36673 a b) (p16630 a b) rfl
theorem p36675 : (c2874 a b) * TCGen.eval a b TCGen.a = (c3618 a b) := tc_inv a b (p36674 a b)
theorem p36676 : (c3618 a b) = (c4845 a b) := tc_sym (p36612 a b)
theorem p36677 : (c3618 a b) * TCGen.eval a b TCGen.b = (c3732 a b) := tc_cong a b (p36676 a b) (p29530 a b) rfl
theorem p36678 : (c3732 a b) * TCGen.eval a b TCGen.B = (c3618 a b) := tc_inv a b (p36677 a b)
theorem p36679 : (c3618 a b) = (c4845 a b) := tc_sym (p36612 a b)
theorem p36680 : (c3617 a b) = (c4850 a b) := tc_col a b (p36679 a b) (p11754 a b) (p16641 a b)
theorem p36681 : (c4850 a b) = (c3617 a b) := tc_sym (p36680 a b)
theorem p36682 : (c1331 a b) = (c2875 a b) := tc_sym (p36616 a b)
theorem p36683 : (c1214 a b) = (c2876 a b) := tc_col a b (p36682 a b) (p3964 a b) (p9454 a b)
theorem p36684 : (c2876 a b) = (c1214 a b) := tc_sym (p36683 a b)
theorem p36685 : (c1331 a b) = (c2875 a b) := tc_sym (p36616 a b)
theorem p36686 : (c1465 a b) = (c4880 a b) := tc_col a b (p36685 a b) (p25453 a b) (p16717 a b)
theorem p36687 : (c4880 a b) = (c1465 a b) := tc_sym (p36686 a b)
theorem p36688 : (c1331 a b) = (c2875 a b) := tc_sym (p36616 a b)
theorem p36689 : (c1331 a b) * TCGen.eval a b TCGen.B = (c2874 a b) := tc_cong a b (p36688 a b) (p9453 a b) rfl
theorem p36690 : (c2874 a b) * TCGen.eval a b TCGen.b = (c1331 a b) := tc_inv a b (p36689 a b)
theorem p36691 : (c1864 a b) = (c5886 a b) := tc_sym (p36619 a b)
theorem p36692 : (c1863 a b) = (c7519 a b) := tc_col a b (p36691 a b) (p5782 a b) (p33234 a b)
theorem p36693 : (c7519 a b) = (c1863 a b) := tc_sym (p36692 a b)
theorem p36694 : (c1864 a b) = (c5886 a b) := tc_sym (p36619 a b)
theorem p36695 : (c1865 a b) = (c5887 a b) := tc_col a b (p36694 a b) (p5783 a b) (p23502 a b)
theorem p36696 : (c5887 a b) = (c1865 a b) := tc_sym (p36695 a b)
theorem p36697 : (c4408 a b) = (c6055 a b) := tc_sym (p36623 a b)
theorem p36698 : (c4409 a b) = (c6056 a b) := tc_col a b (p36697 a b) (p15066 a b) (p24244 a b)
theorem p36699 : (c6056 a b) = (c4409 a b) := tc_sym (p36698 a b)
theorem p36700 : (c4408 a b) = (c6055 a b) := tc_sym (p36623 a b)
theorem p36701 : (c4408 a b) * TCGen.eval a b TCGen.B = (c3610 a b) := tc_cong a b (p36700 a b) (p31829 a b) rfl
theorem p36702 : (c3610 a b) * TCGen.eval a b TCGen.b = (c4408 a b) := tc_inv a b (p36701 a b)
theorem p36703 : (c1925 a b) = (c6566 a b) := tc_sym (p36626 a b)
theorem p36704 : (c5266 a b) = (c6565 a b) := tc_col a b (p36703 a b) (p19828 a b) (p26306 a b)
theorem p36705 : (c6565 a b) = (c5266 a b) := tc_sym (p36704 a b)
theorem p36706 : (c5913 a b) = (c6531 a b) := tc_sym (p36629 a b)
theorem p36707 : (c5913 a b) * TCGen.eval a b TCGen.a = (c3953 a b) := tc_cong a b (p36706 a b) (p26385 a b) rfl
theorem p36708 : (c3953 a b) * TCGen.eval a b TCGen.A = (c5913 a b) := tc_inv a b (p36707 a b)
theorem p36709 : (c5913 a b) = (c6531 a b) := tc_sym (p36629 a b)
theorem p36710 : (c5912 a b) = (c6521 a b) := tc_col a b (p36709 a b) (p23707 a b) (p29306 a b)
theorem p36711 : (c6521 a b) = (c5912 a b) := tc_sym (p36710 a b)
theorem p36712 : (c5913 a b) = (c6531 a b) := tc_sym (p36629 a b)
theorem p36713 : (c5913 a b) * TCGen.eval a b TCGen.b = (c6703 a b) := tc_cong a b (p36712 a b) (p26726 a b) rfl
theorem p36714 : (c6703 a b) * TCGen.eval a b TCGen.B = (c5913 a b) := tc_inv a b (p36713 a b)
theorem p36715 : (c3284 a b) = (c6614 a b) := tc_sym (p36635 a b)
theorem p36716 : (c3284 a b) * TCGen.eval a b TCGen.b = (c6615 a b) := tc_cong a b (p36715 a b) (p26480 a b) rfl
theorem p36717 : (c6615 a b) * TCGen.eval a b TCGen.B = (c3284 a b) := tc_inv a b (p36716 a b)
theorem p36718 : (c5273 a b) = (c6625 a b) := tc_sym (p36638 a b)
theorem p36719 : (c5273 a b) * TCGen.eval a b TCGen.B = (c6626 a b) := tc_cong a b (p36718 a b) (p26514 a b) rfl
theorem p36720 : (c6626 a b) * TCGen.eval a b TCGen.b = (c5273 a b) := tc_inv a b (p36719 a b)
theorem p36721 : (c395 a b) = (c7185 a b) := tc_sym (p36641 a b)
theorem p36722 : (c124 a b) = (c7186 a b) := tc_col a b (p36721 a b) (p1019 a b) (p30486 a b)
theorem p36723 : (c7186 a b) = (c124 a b) := tc_sym (p36722 a b)
theorem p36724 : (c2489 a b) = (c3990 a b) := tc_sym (p36644 a b)
theorem p36725 : (c3142 a b) = (c2204 a b) := tc_col a b (p36724 a b) (p19796 a b) (p13171 a b)
theorem p36726 : (c2204 a b) = (c3142 a b) := tc_sym (p36725 a b)
theorem p36727 : (c3142 a b) = (c2204 a b) := tc_sym (p36726 a b)
theorem p36731 : (c1882 a b) = (c7178 a b) := tc_sym (p36650 a b)
theorem p36732 : (c1882 a b) * TCGen.eval a b TCGen.A = (c7179 a b) := tc_cong a b (p36731 a b) (p30468 a b) rfl
theorem p36733 : (c7179 a b) * TCGen.eval a b TCGen.a = (c1882 a b) := tc_inv a b (p36732 a b)
theorem p36734 : (c1882 a b) = (c7178 a b) := tc_sym (p36650 a b)
theorem p36735 : (c1857 a b) = (c7174 a b) := tc_col a b (p36734 a b) (p5862 a b) (p30467 a b)
theorem p36736 : (c7174 a b) = (c1857 a b) := tc_sym (p36735 a b)
theorem p36737 : (c3309 a b) = (c6664 a b) := tc_sym (p36656 a b)
theorem p36738 : (c7304 a b) = (c6725 a b) := tc_col a b (p36737 a b) (p31795 a b) (p27066 a b)
theorem p36739 : (c6725 a b) = (c7304 a b) := tc_sym (p36738 a b)
theorem p36740 : (c7304 a b) = (c6725 a b) := tc_sym (p36739 a b)
theorem p36744 : (c374 a b) = (c6454 a b) := tc_sym (p36659 a b)
theorem p36745 : (c7285 a b) = (c6601 a b) := tc_col a b (p36744 a b) (p31672 a b) (p26446 a b)
theorem p36746 : (c6601 a b) = (c7285 a b) := tc_sym (p36745 a b)
theorem p36747 : (c7285 a b) = (c6601 a b) := tc_sym (p36746 a b)
theorem p36748 : (c374 a b) = (c6454 a b) := tc_sym (p36659 a b)
theorem p36749 : (c375 a b) = (c6453 a b) := tc_col a b (p36748 a b) (p970 a b) (p25910 a b)
theorem p36750 : (c6453 a b) = (c375 a b) := tc_sym (p36749 a b)
theorem p36751 : (c3835 a b) = (c4849 a b) := tc_sym (p36669 a b)
theorem p36752 : (c3835 a b) * TCGen.eval a b TCGen.A = (c3734 a b) := tc_cong a b (p36751 a b) (p29500 a b) rfl
theorem p36753 : (c3734 a b) * TCGen.eval a b TCGen.a = (c3835 a b) := tc_inv a b (p36752 a b)
theorem p36754 : (c3835 a b) = (c4849 a b) := tc_sym (p36669 a b)
theorem p36755 : (c3835 a b) * TCGen.eval a b TCGen.b = (c3900 a b) := tc_cong a b (p36754 a b) (p29490 a b) rfl
theorem p36756 : (c3900 a b) * TCGen.eval a b TCGen.B = (c3835 a b) := tc_inv a b (p36755 a b)
theorem p36757 : (c3617 a b) = (c4850 a b) := tc_sym (p36681 a b)
theorem p36758 : (c5088 a b) = (c4851 a b) := tc_col a b (p36757 a b) (p25463 a b) (p16643 a b)
theorem p36759 : (c4851 a b) = (c5088 a b) := tc_sym (p36758 a b)
theorem p36760 : (c5088 a b) = (c4851 a b) := tc_sym (p36759 a b)
theorem p36761 : (c1214 a b) = (c2876 a b) := tc_sym (p36684 a b)
theorem p36762 : (c1330 a b) = (c2877 a b) := tc_col a b (p36761 a b) (p4218 a b) (p9456 a b)
theorem p36763 : (c2877 a b) = (c1330 a b) := tc_sym (p36762 a b)
theorem p36764 : (c1465 a b) = (c4880 a b) := tc_sym (p36687 a b)
theorem p36765 : (c5746 a b) = (c4881 a b) := tc_col a b (p36764 a b) (p31532 a b) (p16719 a b)
theorem p36766 : (c4881 a b) = (c5746 a b) := tc_sym (p36765 a b)
theorem p36767 : (c5746 a b) = (c4881 a b) := tc_sym (p36766 a b)
theorem p36768 : (c1465 a b) = (c4880 a b) := tc_sym (p36687 a b)
theorem p36769 : (c1464 a b) = (c5525 a b) := tc_col a b (p36768 a b) (p4381 a b) (p31075 a b)
theorem p36770 : (c5525 a b) = (c1464 a b) := tc_sym (p36769 a b)
theorem p36771 : (c1863 a b) = (c7519 a b) := tc_sym (p36693 a b)
theorem p36772 : (c7286 a b) = (c4648 a b) := tc_col a b (p36771 a b) (p31679 a b) (p34589 a b)
theorem p36773 : (c4648 a b) = (c7286 a b) := tc_sym (p36772 a b)
theorem p36774 : (c7286 a b) = (c4648 a b) := tc_sym (p36773 a b)
theorem p36775 : (c1865 a b) = (c5887 a b) := tc_sym (p36696 a b)
theorem p36776 : (c1036 a b) = (c5888 a b) := tc_col a b (p36775 a b) (p5831 a b) (p23504 a b)
theorem p36777 : (c5888 a b) = (c1036 a b) := tc_sym (p36776 a b)
theorem p36778 : (c4409 a b) = (c6056 a b) := tc_sym (p36699 a b)
theorem p36779 : (c4409 a b) * TCGen.eval a b TCGen.B = (c6057 a b) := tc_cong a b (p36778 a b) (p24246 a b) rfl
theorem p36781 : (c5266 a b) = (c6565 a b) := tc_sym (p36705 a b)
theorem p36782 : (c4427 a b) = (c6564 a b) := tc_col a b (p36781 a b) (p35985 a b) (p26304 a b)
theorem p36783 : (c6564 a b) = (c4427 a b) := tc_sym (p36782 a b)
theorem p36784 : (c5912 a b) = (c6521 a b) := tc_sym (p36711 a b)
theorem p36785 : (c5912 a b) * TCGen.eval a b TCGen.A = (c3954 a b) := tc_cong a b (p36784 a b) (p26164 a b) rfl
theorem p36786 : (c3954 a b) * TCGen.eval a b TCGen.a = (c5912 a b) := tc_inv a b (p36785 a b)
theorem p36787 : (c5912 a b) = (c6521 a b) := tc_sym (p36711 a b)
theorem p36788 : (c5912 a b) * TCGen.eval a b TCGen.b = (c6718 a b) := tc_cong a b (p36787 a b) (p29308 a b) rfl
theorem p36789 : (c6718 a b) * TCGen.eval a b TCGen.B = (c5912 a b) := tc_inv a b (p36788 a b)
theorem p36790 : (c5912 a b) = (c6521 a b) := tc_sym (p36711 a b)
theorem p36791 : (c5911 a b) = (c6647 a b) := tc_col a b (p36790 a b) (p23705 a b) (p29311 a b)
theorem p36792 : (c6647 a b) = (c5911 a b) := tc_sym (p36791 a b)
theorem p36793 : (c124 a b) = (c7186 a b) := tc_sym (p36723 a b)
theorem p36794 : (c123 a b) = (c7187 a b) := tc_col a b (p36793 a b) (p308 a b) (p30488 a b)
theorem p36795 : (c7187 a b) = (c123 a b) := tc_sym (p36794 a b)
theorem p36796 : (c2204 a b) = (c3142 a b) := tc_sym (p36727 a b)
theorem p36797 : (c1644 a b) = (c3143 a b) := tc_col a b (p36796 a b) (p12947 a b) (p10261 a b)
theorem p36798 : (c3143 a b) = (c1644 a b) := tc_sym (p36797 a b)
theorem p36799 : (c2204 a b) = (c3142 a b) := tc_sym (p36727 a b)
theorem p36800 : (c2204 a b) * TCGen.eval a b TCGen.A = (c2489 a b) := tc_cong a b (p36799 a b) (p19795 a b) rfl
theorem p36801 : (c2489 a b) * TCGen.eval a b TCGen.a = (c2204 a b) := tc_inv a b (p36800 a b)
theorem p36802 : (c2204 a b) = (c3142 a b) := tc_sym (p36727 a b)
theorem p36803 : (c3965 a b) = (c3277 a b) := tc_col a b (p36802 a b) (p27103 a b) (p19798 a b)
theorem p36804 : (c3277 a b) = (c3965 a b) := tc_sym (p36803 a b)
theorem p36805 : (c3965 a b) = (c3277 a b) := tc_sym (p36804 a b)
theorem p36806 : (c3065 a b) * TCGen.eval a b TCGen.A = (c1644 a b) := tc_cong a b rfl (p32873 a b) (p36798 a b)
theorem p36807 : (c1644 a b) * TCGen.eval a b TCGen.a = (c3065 a b) := tc_inv a b (p36806 a b)
theorem p36808 : (c1857 a b) = (c7174 a b) := tc_sym (p36736 a b)
theorem p36809 : (c1858 a b) = (c7175 a b) := tc_col a b (p36808 a b) (p5769 a b) (p30456 a b)
theorem p36810 : (c7175 a b) = (c1858 a b) := tc_sym (p36809 a b)
theorem p36811 : (c1857 a b) = (c7174 a b) := tc_sym (p36736 a b)
theorem p36812 : (c1933 a b) = (c696 a b) := tc_col a b (p36811 a b) (p6025 a b) (p30455 a b)
theorem p36813 : (c696 a b) = (c1933 a b) := tc_sym (p36812 a b)
theorem p36814 : (c1933 a b) = (c696 a b) := tc_sym (p36813 a b)
theorem p36815 : (c6725 a b) = (c7304 a b) := tc_sym (p36740 a b)
theorem p36816 : (c6725 a b) * TCGen.eval a b TCGen.A = (c3309 a b) := tc_cong a b (p36815 a b) (p31796 a b) rfl
theorem p36817 : (c3309 a b) * TCGen.eval a b TCGen.a = (c6725 a b) := tc_inv a b (p36816 a b)
theorem p36821 : (c6601 a b) = (c7285 a b) := tc_sym (p36747 a b)
theorem p36822 : (c6601 a b) * TCGen.eval a b TCGen.A = (c374 a b) := tc_cong a b (p36821 a b) (p31673 a b) rfl
theorem p36824 : (c6601 a b) = (c7285 a b) := tc_sym (p36747 a b)
theorem p36825 : (c6645 a b) = (c1862 a b) := tc_col a b (p36824 a b) (p26558 a b) (p31674 a b)
theorem p36826 : (c1862 a b) = (c6645 a b) := tc_sym (p36825 a b)
theorem p36827 : (c6645 a b) = (c1862 a b) := tc_sym (p36826 a b)
theorem p36828 : (c6601 a b) = (c7285 a b) := tc_sym (p36747 a b)
theorem p36829 : (c6601 a b) * TCGen.eval a b TCGen.B = (c4648 a b) := tc_cong a b (p36828 a b) (p31676 a b) (p36774 a b)
theorem p36830 : (c6601 a b) = (c4649 a b) := tc_col_i a b (p36829 a b) (p16063 a b) rfl
theorem p36831 : (c4649 a b) = (c6601 a b) := tc_sym (p36830 a b)
theorem p36832 : (c6601 a b) = (c4649 a b) := tc_sym (p36831 a b)
theorem p36833 : (c375 a b) = (c6453 a b) := tc_sym (p36750 a b)
theorem p36834 : (c2656 a b) = (c6452 a b) := tc_col a b (p36833 a b) (p29788 a b) (p25908 a b)
theorem p36835 : (c6452 a b) = (c2656 a b) := tc_sym (p36834 a b)
theorem p36836 : (c4851 a b) = (c5088 a b) := tc_sym (p36760 a b)
theorem p36837 : (c4852 a b) = (c6449 a b) := tc_col a b (p36836 a b) (p16645 a b) (p25899 a b)
theorem p36838 : (c6449 a b) = (c4852 a b) := tc_sym (p36837 a b)
theorem p36839 : (c4851 a b) = (c5088 a b) := tc_sym (p36760 a b)
theorem p36840 : (c4851 a b) * TCGen.eval a b TCGen.A = (c3836 a b) := tc_cong a b (p36839 a b) (p17610 a b) rfl
theorem p36842 : (c4851 a b) = (c5088 a b) := tc_sym (p36760 a b)
theorem p36843 : (c4851 a b) * TCGen.eval a b TCGen.b = (c3617 a b) := tc_cong a b (p36842 a b) (p25464 a b) rfl
theorem p36845 : (c1330 a b) = (c2877 a b) := tc_sym (p36763 a b)
theorem p36846 : (c1433 a b) = (c2878 a b) := tc_col a b (p36845 a b) (p4304 a b) (p9458 a b)
theorem p36847 : (c2878 a b) = (c1433 a b) := tc_sym (p36846 a b)
theorem p36848 : (c4881 a b) = (c5746 a b) := tc_sym (p36767 a b)
theorem p36849 : (c7230 a b) = (c1463 a b) := tc_col a b (p36848 a b) (p31217 a b) (p23076 a b)
theorem p36850 : (c1463 a b) = (c7230 a b) := tc_sym (p36849 a b)
theorem p36851 : (c7230 a b) = (c1463 a b) := tc_sym (p36850 a b)
theorem p36852 : (c4881 a b) = (c5746 a b) := tc_sym (p36767 a b)
theorem p36853 : (c4881 a b) * TCGen.eval a b TCGen.A = (c1465 a b) := tc_cong a b (p36852 a b) (p31533 a b) rfl
theorem p36854 : (c1465 a b) * TCGen.eval a b TCGen.a = (c4881 a b) := tc_inv a b (p36853 a b)
theorem p36855 : (c4881 a b) = (c5746 a b) := tc_sym (p36767 a b)
theorem p36856 : (c4990 a b) = (c5745 a b) := tc_col a b (p36855 a b) (p17037 a b) (p23075 a b)
theorem p36857 : (c5745 a b) = (c4990 a b) := tc_sym (p36856 a b)
theorem p36858 : (c1464 a b) = (c5525 a b) := tc_sym (p36770 a b)
theorem p36859 : (c1464 a b) * TCGen.eval a b TCGen.B = (c2717 a b) := tc_cong a b (p36858 a b) (p29858 a b) rfl
theorem p36860 : (c2717 a b) * TCGen.eval a b TCGen.b = (c1464 a b) := tc_inv a b (p36859 a b)
theorem p36861 : (c4648 a b) = (c7286 a b) := tc_sym (p36774 a b)
theorem p36862 : (c4648 a b) * TCGen.eval a b TCGen.B = (c1863 a b) := tc_cong a b (p36861 a b) (p31678 a b) rfl
theorem p36863 : (c1863 a b) * TCGen.eval a b TCGen.b = (c4648 a b) := tc_inv a b (p36862 a b)
theorem p36864 : (c1036 a b) = (c5888 a b) := tc_sym (p36777 a b)
theorem p36865 : (c1037 a b) = (c5889 a b) := tc_col a b (p36864 a b) (p5833 a b) (p23506 a b)
theorem p36866 : (c5889 a b) = (c1037 a b) := tc_sym (p36865 a b)
theorem p36867 : (c4427 a b) = (c6564 a b) := tc_sym (p36783 a b)
theorem p36868 : (c4426 a b) = (c6563 a b) := tc_col a b (p36867 a b) (p15117 a b) (p26302 a b)
theorem p36869 : (c6563 a b) = (c4426 a b) := tc_sym (p36868 a b)
theorem p36870 : (c5911 a b) = (c6647 a b) := tc_sym (p36792 a b)
theorem p36871 : (c5910 a b) = (c6646 a b) := tc_col a b (p36870 a b) (p23703 a b) (p26563 a b)
theorem p36872 : (c6646 a b) = (c5910 a b) := tc_sym (p36871 a b)
theorem p36873 : (c5911 a b) = (c6647 a b) := tc_sym (p36792 a b)
theorem p36874 : (c5911 a b) * TCGen.eval a b TCGen.B = (c6714 a b) := tc_cong a b (p36873 a b) (p26860 a b) rfl
theorem p36875 : (c6714 a b) * TCGen.eval a b TCGen.b = (c5911 a b) := tc_inv a b (p36874 a b)
theorem p36876 : (c123 a b) = (c7187 a b) := tc_sym (p36795 a b)
theorem p36877 : (c426 a b) = (c7188 a b) := tc_col a b (p36876 a b) (p1180 a b) (p30490 a b)
theorem p36878 : (c7188 a b) = (c426 a b) := tc_sym (p36877 a b)
theorem p36879 : (c3065 a b) * TCGen.eval a b TCGen.A = (c1644 a b) := tc_inv a b (p36807 a b)
theorem p36880 : (c1644 a b) = (c3143 a b) := tc_sym (p36798 a b)
theorem p36881 : (c1643 a b) = (c3174 a b) := tc_col a b (p36880 a b) (p5109 a b) (p32875 a b)
theorem p36882 : (c3174 a b) = (c1643 a b) := tc_sym (p36881 a b)
theorem p36883 : (c3277 a b) = (c3965 a b) := tc_sym (p36805 a b)
theorem p36884 : (c3277 a b) * TCGen.eval a b TCGen.a = (c4040 a b) := tc_cong a b (p36883 a b) (p27091 a b) rfl
theorem p36885 : (c4040 a b) * TCGen.eval a b TCGen.A = (c3277 a b) := tc_inv a b (p36884 a b)
theorem p36886 : (c3277 a b) = (c3965 a b) := tc_sym (p36805 a b)
theorem p36887 : (c3278 a b) = (c6722 a b) := tc_col a b (p36886 a b) (p10639 a b) (p27058 a b)
theorem p36888 : (c6722 a b) = (c3278 a b) := tc_sym (p36887 a b)
theorem p36889 : (c3277 a b) = (c3965 a b) := tc_sym (p36805 a b)
theorem p36890 : (c3277 a b) * TCGen.eval a b TCGen.b = (c3951 a b) := tc_cong a b (p36889 a b) (p13083 a b) rfl
theorem p36891 : (c3951 a b) * TCGen.eval a b TCGen.B = (c3277 a b) := tc_inv a b (p36890 a b)
theorem p36892 : (c3277 a b) = (c3965 a b) := tc_sym (p36805 a b)
theorem p36893 : (c3277 a b) * TCGen.eval a b TCGen.B = (c2204 a b) := tc_cong a b (p36892 a b) (p27104 a b) rfl
theorem p36894 : (c2204 a b) * TCGen.eval a b TCGen.b = (c3277 a b) := tc_inv a b (p36893 a b)
theorem p36895 : (c1858 a b) = (c7175 a b) := tc_sym (p36810 a b)
theorem p36896 : (c1858 a b) * TCGen.eval a b TCGen.B = (c2194 a b) := tc_cong a b (p36895 a b) (p30458 a b) rfl
theorem p36897 : (c2194 a b) * TCGen.eval a b TCGen.b = (c1858 a b) := tc_inv a b (p36896 a b)
theorem p36898 : (c696 a b) = (c1933 a b) := tc_sym (p36814 a b)
theorem p36899 : (c696 a b) * TCGen.eval a b TCGen.a = (c1857 a b) := tc_cong a b (p36898 a b) (p6024 a b) rfl
theorem p36900 : (c1857 a b) * TCGen.eval a b TCGen.A = (c696 a b) := tc_inv a b (p36899 a b)
theorem p36901 : (c696 a b) = (c1933 a b) := tc_sym (p36814 a b)
theorem p36902 : (c684 a b) = (c1932 a b) := tc_col a b (p36901 a b) (p4945 a b) (p6023 a b)
theorem p36903 : (c1932 a b) = (c684 a b) := tc_sym (p36902 a b)
theorem p36904 : (c1862 a b) = (c6645 a b) := tc_sym (p36827 a b)
theorem p36905 : (c1862 a b) * TCGen.eval a b TCGen.a = (c5910 a b) := tc_cong a b (p36904 a b) (p26560 a b) (p36872 a b)
theorem p36906 : (c5910 a b) * TCGen.eval a b TCGen.A = (c1862 a b) := tc_inv a b (p36905 a b)
theorem p36907 : (c1862 a b) = (c6645 a b) := tc_sym (p36827 a b)
theorem p36908 : (c1862 a b) * TCGen.eval a b TCGen.B = (c4649 a b) := tc_cong a b (p36907 a b) (p26559 a b) (p36832 a b)
theorem p36909 : (c4649 a b) * TCGen.eval a b TCGen.b = (c1862 a b) := tc_inv a b (p36908 a b)
theorem p36910 : (c4649 a b) = (c6601 a b) := tc_sym (p36832 a b)
theorem p36911 : (c4650 a b) = (c6602 a b) := tc_col a b (p36910 a b) (p16065 a b) (p26448 a b)
theorem p36912 : (c6602 a b) = (c4650 a b) := tc_sym (p36911 a b)
theorem p36913 : (c4649 a b) = (c6601 a b) := tc_sym (p36832 a b)
theorem p36914 : (c4649 a b) * TCGen.eval a b TCGen.A = (c374 a b) := tc_cong a b (p36913 a b) (p36822 a b) rfl
theorem p36915 : (c374 a b) * TCGen.eval a b TCGen.a = (c4649 a b) := tc_inv a b (p36914 a b)
theorem p36916 : (c2656 a b) = (c6452 a b) := tc_sym (p36835 a b)
theorem p36917 : (c2865 a b) = (c6451 a b) := tc_col a b (p36916 a b) (p29813 a b) (p25906 a b)
theorem p36918 : (c6451 a b) = (c2865 a b) := tc_sym (p36917 a b)
theorem p36919 : (c4852 a b) = (c6449 a b) := tc_sym (p36838 a b)
theorem p36920 : (c4852 a b) * TCGen.eval a b TCGen.b = (c6450 a b) := tc_cong a b (p36919 a b) (p25901 a b) rfl
theorem p36921 : (c6450 a b) * TCGen.eval a b TCGen.B = (c4852 a b) := tc_inv a b (p36920 a b)
theorem p36922 : (c1433 a b) = (c2878 a b) := tc_sym (p36847 a b)
theorem p36923 : (c1434 a b) = (c2879 a b) := tc_col a b (p36922 a b) (p4306 a b) (p9460 a b)
theorem p36924 : (c2879 a b) = (c1434 a b) := tc_sym (p36923 a b)
theorem p36925 : (c1463 a b) = (c7230 a b) := tc_sym (p36851 a b)
theorem p36926 : (c1463 a b) * TCGen.eval a b TCGen.A = (c4881 a b) := tc_cong a b (p36925 a b) (p31218 a b) rfl
theorem p36927 : (c4881 a b) * TCGen.eval a b TCGen.a = (c1463 a b) := tc_inv a b (p36926 a b)
theorem p36928 : (c1463 a b) = (c7230 a b) := tc_sym (p36851 a b)
theorem p36929 : (c573 a b) = (c7231 a b) := tc_col a b (p36928 a b) (p4377 a b) (p31219 a b)
theorem p36930 : (c7231 a b) = (c573 a b) := tc_sym (p36929 a b)
theorem p36931 : (c4990 a b) = (c5745 a b) := tc_sym (p36857 a b)
theorem p36932 : (c4990 a b) * TCGen.eval a b TCGen.a = (c5744 a b) := tc_cong a b (p36931 a b) (p23073 a b) rfl
theorem p36934 : (c1037 a b) = (c5889 a b) := tc_sym (p36866 a b)
theorem p36935 : (c1162 a b) = (c5890 a b) := tc_col a b (p36934 a b) (p15868 a b) (p23508 a b)
theorem p36936 : (c5890 a b) = (c1162 a b) := tc_sym (p36935 a b)
theorem p36937 : (c4426 a b) = (c6563 a b) := tc_sym (p36869 a b)
theorem p36938 : (c4426 a b) * TCGen.eval a b TCGen.a = (c6562 a b) := tc_cong a b (p36937 a b) (p26300 a b) rfl
theorem p36939 : (c6562 a b) * TCGen.eval a b TCGen.A = (c4426 a b) := tc_inv a b (p36938 a b)
theorem p36940 : (c426 a b) = (c7188 a b) := tc_sym (p36878 a b)
theorem p36941 : (c518 a b) = (c7189 a b) := tc_col a b (p36940 a b) (p1452 a b) (p30492 a b)
theorem p36942 : (c7189 a b) = (c518 a b) := tc_sym (p36941 a b)
theorem p36943 : (c1643 a b) = (c3174 a b) := tc_sym (p36882 a b)
theorem p36944 : (c2207 a b) = (c3173 a b) := tc_col a b (p36943 a b) (p12952 a b) (p10336 a b)
theorem p36945 : (c3173 a b) = (c2207 a b) := tc_sym (p36944 a b)
theorem p36946 : (c3278 a b) = (c6722 a b) := tc_sym (p36888 a b)
theorem p36947 : (c3279 a b) = (c6721 a b) := tc_col a b (p36946 a b) (p10641 a b) (p27056 a b)
theorem p36948 : (c6721 a b) = (c3279 a b) := tc_sym (p36947 a b)
theorem p36949 : (c3278 a b) = (c6722 a b) := tc_sym (p36888 a b)
theorem p36950 : (c3278 a b) * TCGen.eval a b TCGen.B = (c7152 a b) := tc_cong a b (p36949 a b) (p30394 a b) rfl
theorem p36951 : (c7152 a b) * TCGen.eval a b TCGen.b = (c3278 a b) := tc_inv a b (p36950 a b)
theorem p36952 : (c684 a b) = (c1932 a b) := tc_sym (p36903 a b)
theorem p36953 : (c908 a b) = (c1931 a b) := tc_col a b (p36952 a b) (p18674 a b) (p6021 a b)
theorem p36954 : (c1931 a b) = (c908 a b) := tc_sym (p36953 a b)
theorem p36955 : (c4650 a b) = (c6602 a b) := tc_sym (p36912 a b)
theorem p36956 : (c4650 a b) * TCGen.eval a b TCGen.b = (c6603 a b) := tc_cong a b (p36955 a b) (p26450 a b) rfl
theorem p36957 : (c6603 a b) * TCGen.eval a b TCGen.B = (c4650 a b) := tc_inv a b (p36956 a b)
theorem p36958 : (c2865 a b) = (c6451 a b) := tc_sym (p36918 a b)
theorem p36959 : (c3735 a b) = (c6450 a b) := tc_col a b (p36958 a b) (p29803 a b) (p25904 a b)
theorem p36960 : (c6450 a b) = (c3735 a b) := tc_sym (p36959 a b)
theorem p36961 : (c1434 a b) = (c2879 a b) := tc_sym (p36924 a b)
theorem p36962 : (c2532 a b) = (c2880 a b) := tc_col a b (p36961 a b) (p15975 a b) (p9462 a b)
theorem p36963 : (c2880 a b) = (c2532 a b) := tc_sym (p36962 a b)
theorem p36964 : (c573 a b) = (c7231 a b) := tc_sym (p36930 a b)
theorem p36965 : (c560 a b) = (c7232 a b) := tc_col a b (p36964 a b) (p1668 a b) (p31221 a b)
theorem p36966 : (c7232 a b) = (c560 a b) := tc_sym (p36965 a b)
theorem p36967 : (c1162 a b) = (c5890 a b) := tc_sym (p36936 a b)
theorem p36968 : (c1187 a b) = (c5891 a b) := tc_col a b (p36967 a b) (p15876 a b) (p23510 a b)
theorem p36969 : (c5891 a b) = (c1187 a b) := tc_sym (p36968 a b)
theorem p36970 : (c518 a b) = (c7189 a b) := tc_sym (p36942 a b)
theorem p36971 : (c1820 a b) = (c7190 a b) := tc_col a b (p36970 a b) (p5625 a b) (p30494 a b)
theorem p36972 : (c7190 a b) = (c1820 a b) := tc_sym (p36971 a b)
theorem p36973 : (c2207 a b) = (c3173 a b) := tc_sym (p36945 a b)
theorem p36974 : (c2207 a b) * TCGen.eval a b TCGen.B = (c3172 a b) := tc_cong a b (p36973 a b) (p10334 a b) rfl
theorem p36975 : (c3172 a b) * TCGen.eval a b TCGen.b = (c2207 a b) := tc_inv a b (p36974 a b)
theorem p36976 : (c3279 a b) = (c6721 a b) := tc_sym (p36948 a b)
theorem p36977 : (c3279 a b) * TCGen.eval a b TCGen.A = (c6720 a b) := tc_cong a b (p36976 a b) (p27054 a b) rfl
theorem p36978 : (c6720 a b) * TCGen.eval a b TCGen.a = (c3279 a b) := tc_inv a b (p36977 a b)
theorem p36979 : (c908 a b) = (c1931 a b) := tc_sym (p36954 a b)
theorem p36980 : (c907 a b) = (c1930 a b) := tc_col a b (p36979 a b) (p2720 a b) (p6019 a b)
theorem p36981 : (c1930 a b) = (c907 a b) := tc_sym (p36980 a b)
theorem p36982 : (c3735 a b) = (c6450 a b) := tc_sym (p36960 a b)
theorem p36983 : (c3734 a b) = (c4852 a b) := tc_col a b (p36982 a b) (p12361 a b) (p36921 a b)
theorem p36984 : (c4852 a b) = (c3734 a b) := tc_sym (p36983 a b)
theorem p36985 : (c2532 a b) = (c2880 a b) := tc_sym (p36963 a b)
theorem p36986 : (c2531 a b) = (c2881 a b) := tc_col a b (p36985 a b) (p8319 a b) (p9464 a b)
theorem p36987 : (c2881 a b) = (c2531 a b) := tc_sym (p36986 a b)
theorem p36988 : (c560 a b) = (c7232 a b) := tc_sym (p36966 a b)
theorem p36989 : (c495 a b) = (c7233 a b) := tc_col a b (p36988 a b) (p1637 a b) (p31223 a b)
theorem p36990 : (c7233 a b) = (c495 a b) := tc_sym (p36989 a b)
theorem p36991 : (c1187 a b) = (c5891 a b) := tc_sym (p36969 a b)
theorem p36992 : (c1186 a b) = (c5892 a b) := tc_col a b (p36991 a b) (p3487 a b) (p23512 a b)
theorem p36993 : (c5892 a b) = (c1186 a b) := tc_sym (p36992 a b)
theorem p36994 : (c1820 a b) = (c7190 a b) := tc_sym (p36972 a b)
theorem p36995 : (c5769 a b) = (c5112 a b) := tc_col a b (p36994 a b) (p23138 a b) (p30496 a b)
theorem p36996 : (c5112 a b) = (c5769 a b) := tc_sym (p36995 a b)
theorem p36997 : (c5769 a b) = (c5112 a b) := tc_sym (p36996 a b)
theorem p36998 : (c907 a b) = (c1930 a b) := tc_sym (p36981 a b)
theorem p36999 : (c1878 a b) = (c1929 a b) := tc_col a b (p36998 a b) (p17888 a b) (p6017 a b)
theorem p37000 : (c1929 a b) = (c1878 a b) := tc_sym (p36999 a b)
theorem p37001 : (c3734 a b) = (c4852 a b) := tc_sym (p36984 a b)
theorem p37002 : (c3835 a b) = (c4853 a b) := tc_col a b (p37001 a b) (p36753 a b) (p16647 a b)
theorem p37003 : (c4853 a b) = (c3835 a b) := tc_sym (p37002 a b)
theorem p37004 : (c3734 a b) = (c4852 a b) := tc_sym (p36984 a b)
theorem p37005 : (c3733 a b) = (c4851 a b) := tc_col a b (p37004 a b) (p12359 a b) (p16646 a b)
theorem p37006 : (c4851 a b) = (c3733 a b) := tc_sym (p37005 a b)
theorem p37007 : (c2531 a b) = (c2881 a b) := tc_sym (p36987 a b)
theorem p37008 : (c2531 a b) * TCGen.eval a b TCGen.a = (c2391 a b) := tc_cong a b (p37007 a b) (p9466 a b) rfl
theorem p37009 : (c2391 a b) * TCGen.eval a b TCGen.A = (c2531 a b) := tc_inv a b (p37008 a b)
theorem p37010 : (c495 a b) = (c7233 a b) := tc_sym (p36990 a b)
theorem p37011 : (c390 a b) = (c7234 a b) := tc_col a b (p37010 a b) (p1538 a b) (p31225 a b)
theorem p37012 : (c7234 a b) = (c390 a b) := tc_sym (p37011 a b)
theorem p37013 : (c1186 a b) = (c5892 a b) := tc_sym (p36993 a b)
theorem p37014 : (c1186 a b) * TCGen.eval a b TCGen.b = (c892 a b) := tc_cong a b (p37013 a b) (p23514 a b) rfl
theorem p37015 : (c892 a b) * TCGen.eval a b TCGen.B = (c1186 a b) := tc_inv a b (p37014 a b)
theorem p37016 : (c5112 a b) = (c5769 a b) := tc_sym (p36997 a b)
theorem p37017 : (c5112 a b) * TCGen.eval a b TCGen.a = (c1820 a b) := tc_cong a b (p37016 a b) (p23139 a b) rfl
theorem p37018 : (c1820 a b) * TCGen.eval a b TCGen.A = (c5112 a b) := tc_inv a b (p37017 a b)
theorem p37019 : (c5112 a b) = (c5769 a b) := tc_sym (p36997 a b)
theorem p37020 : (c5598 a b) = (c1822 a b) := tc_col a b (p37019 a b) (p21865 a b) (p31479 a b)
theorem p37021 : (c1822 a b) = (c5598 a b) := tc_sym (p37020 a b)
theorem p37022 : (c5598 a b) = (c1822 a b) := tc_sym (p37021 a b)
theorem p37023 : (c5112 a b) = (c5769 a b) := tc_sym (p36997 a b)
theorem p37024 : (c5111 a b) = (c5770 a b) := tc_col a b (p37023 a b) (p17405 a b) (p23140 a b)
theorem p37025 : (c5770 a b) = (c5111 a b) := tc_sym (p37024 a b)
theorem p37026 : (c1878 a b) = (c1929 a b) := tc_sym (p37000 a b)
theorem p37027 : (c1879 a b) = (c1928 a b) := tc_col a b (p37026 a b) (p5815 a b) (p6015 a b)
theorem p37028 : (c1928 a b) = (c1879 a b) := tc_sym (p37027 a b)
theorem p37029 : (c3835 a b) = (c4853 a b) := tc_sym (p37003 a b)
theorem p37030 : (c3834 a b) = (c4854 a b) := tc_col a b (p37029 a b) (p12666 a b) (p16649 a b)
theorem p37031 : (c4854 a b) = (c3834 a b) := tc_sym (p37030 a b)
theorem p37032 : (c3733 a b) = (c4851 a b) := tc_sym (p37006 a b)
theorem p37033 : (c3733 a b) * TCGen.eval a b TCGen.A = (c3836 a b) := tc_cong a b (p37032 a b) (p36840 a b) rfl
theorem p37034 : (c3836 a b) * TCGen.eval a b TCGen.a = (c3733 a b) := tc_inv a b (p37033 a b)
theorem p37035 : (c3733 a b) = (c4851 a b) := tc_sym (p37006 a b)
theorem p37036 : (c3733 a b) * TCGen.eval a b TCGen.b = (c3617 a b) := tc_cong a b (p37035 a b) (p36843 a b) rfl
theorem p37037 : (c3617 a b) * TCGen.eval a b TCGen.B = (c3733 a b) := tc_inv a b (p37036 a b)
theorem p37038 : (c390 a b) = (c7234 a b) := tc_sym (p37012 a b)
theorem p37039 : (c391 a b) = (c7235 a b) := tc_col a b (p37038 a b) (p1008 a b) (p31227 a b)
theorem p37040 : (c7235 a b) = (c391 a b) := tc_sym (p37039 a b)
theorem p37041 : (c1822 a b) = (c5598 a b) := tc_sym (p37022 a b)
theorem p37042 : (c1822 a b) * TCGen.eval a b TCGen.a = (c5112 a b) := tc_cong a b (p37041 a b) (p21864 a b) rfl
theorem p37043 : (c5112 a b) * TCGen.eval a b TCGen.A = (c1822 a b) := tc_inv a b (p37042 a b)
theorem p37044 : (c1822 a b) = (c5598 a b) := tc_sym (p37022 a b)
theorem p37045 : (c1821 a b) = (c5597 a b) := tc_col a b (p37044 a b) (p5630 a b) (p21863 a b)
theorem p37046 : (c5597 a b) = (c1821 a b) := tc_sym (p37045 a b)
theorem p37047 : (c5111 a b) = (c5770 a b) := tc_sym (p37025 a b)
theorem p37048 : (c5111 a b) * TCGen.eval a b TCGen.a = (c5771 a b) := tc_cong a b (p37047 a b) (p23142 a b) rfl
theorem p37049 : (c5771 a b) * TCGen.eval a b TCGen.A = (c5111 a b) := tc_inv a b (p37048 a b)
theorem p37050 : (c1879 a b) = (c1928 a b) := tc_sym (p37028 a b)
theorem p37051 : (c5121 a b) = (c1927 a b) := tc_col a b (p37050 a b) (p17856 a b) (p6013 a b)
theorem p37052 : (c1927 a b) = (c5121 a b) := tc_sym (p37051 a b)
theorem p37053 : (c5121 a b) = (c1927 a b) := tc_sym (p37052 a b)
theorem p37054 : (c3834 a b) = (c4854 a b) := tc_sym (p37031 a b)
theorem p37055 : (c3834 a b) * TCGen.eval a b TCGen.B = (c3901 a b) := tc_cong a b (p37054 a b) (p29458 a b) rfl
theorem p37056 : (c3901 a b) * TCGen.eval a b TCGen.b = (c3834 a b) := tc_inv a b (p37055 a b)
theorem p37057 : (c391 a b) = (c7235 a b) := tc_sym (p37040 a b)
theorem p37058 : (c542 a b) = (c7236 a b) := tc_col a b (p37057 a b) (p1569 a b) (p31229 a b)
theorem p37059 : (c7236 a b) = (c542 a b) := tc_sym (p37058 a b)
theorem p37060 : (c1821 a b) = (c5597 a b) := tc_sym (p37046 a b)
theorem p37061 : (c1821 a b) * TCGen.eval a b TCGen.b = (c3015 a b) := tc_cong a b (p37060 a b) (p30298 a b) rfl
theorem p37062 : (c3015 a b) * TCGen.eval a b TCGen.B = (c1821 a b) := tc_inv a b (p37061 a b)
theorem p37063 : (c1927 a b) = (c5121 a b) := tc_sym (p37053 a b)
theorem p37064 : (c1927 a b) * TCGen.eval a b TCGen.a = (c5156 a b) := tc_cong a b (p37063 a b) (p18482 a b) rfl
theorem p37065 : (c5156 a b) * TCGen.eval a b TCGen.A = (c1927 a b) := tc_inv a b (p37064 a b)
theorem p37066 : (c1927 a b) = (c5121 a b) := tc_sym (p37053 a b)
theorem p37067 : (c1927 a b) * TCGen.eval a b TCGen.A = (c1879 a b) := tc_cong a b (p37066 a b) (p17857 a b) rfl
theorem p37068 : (c1879 a b) * TCGen.eval a b TCGen.a = (c1927 a b) := tc_inv a b (p37067 a b)
theorem p37069 : (c1927 a b) = (c5121 a b) := tc_sym (p37053 a b)
theorem p37070 : (c1927 a b) * TCGen.eval a b TCGen.b = (c5122 a b) := tc_cong a b (p37069 a b) (p17477 a b) rfl
theorem p37071 : (c5122 a b) * TCGen.eval a b TCGen.B = (c1927 a b) := tc_inv a b (p37070 a b)
theorem p37072 : (c1927 a b) = (c5121 a b) := tc_sym (p37053 a b)
theorem p37073 : (c1926 a b) = (c5124 a b) := tc_col a b (p37072 a b) (p6011 a b) (p17483 a b)
theorem p37074 : (c5124 a b) = (c1926 a b) := tc_sym (p37073 a b)
theorem p37075 : (c542 a b) = (c7236 a b) := tc_sym (p37059 a b)
theorem p37076 : (c2303 a b) = (c3419 a b) := tc_col a b (p37075 a b) (p7301 a b) (p31231 a b)
theorem p37077 : (c3419 a b) = (c2303 a b) := tc_sym (p37076 a b)
theorem p37078 : (c1926 a b) = (c5124 a b) := tc_sym (p37074 a b)
theorem p37079 : (c1926 a b) * TCGen.eval a b TCGen.a = (c5872 a b) := tc_cong a b (p37078 a b) (p23468 a b) rfl
theorem p37080 : (c5872 a b) * TCGen.eval a b TCGen.A = (c1926 a b) := tc_inv a b (p37079 a b)
theorem p37081 : (c1926 a b) = (c5124 a b) := tc_sym (p37074 a b)
theorem p37082 : (c1926 a b) * TCGen.eval a b TCGen.B = (c5125 a b) := tc_cong a b (p37081 a b) (p17485 a b) rfl
theorem p37083 : (c5125 a b) * TCGen.eval a b TCGen.b = (c1926 a b) := tc_inv a b (p37082 a b)
theorem p37084 : (c2303 a b) = (c3419 a b) := tc_sym (p37077 a b)
theorem p37085 : (c2846 a b) = (c3359 a b) := tc_col a b (p37084 a b) (p29203 a b) (p11047 a b)
theorem p37086 : (c3359 a b) = (c2846 a b) := tc_sym (p37085 a b)
theorem p37087 : (c2303 a b) = (c3419 a b) := tc_sym (p37077 a b)
theorem p37088 : (c2302 a b) = (c3391 a b) := tc_col a b (p37087 a b) (p7299 a b) (p30936 a b)
theorem p37089 : (c3391 a b) = (c2302 a b) := tc_sym (p37088 a b)
theorem p37090 : (c2303 a b) = (c3419 a b) := tc_sym (p37077 a b)
theorem p37091 : (c2562 a b) = (c3479 a b) := tc_col a b (p37090 a b) (p8397 a b) (p11214 a b)
theorem p37092 : (c3479 a b) = (c2562 a b) := tc_sym (p37091 a b)
theorem p37093 : (c2846 a b) = (c3359 a b) := tc_sym (p37086 a b)
theorem p37094 : (c2847 a b) = (c1275 a b) := tc_col a b (p37093 a b) (p9384 a b) (p10847 a b)
theorem p37095 : (c1275 a b) = (c2847 a b) := tc_sym (p37094 a b)
theorem p37096 : (c2847 a b) = (c1275 a b) := tc_sym (p37095 a b)
theorem p37097 : (c2846 a b) = (c3359 a b) := tc_sym (p37086 a b)
theorem p37098 : (c2846 a b) * TCGen.eval a b TCGen.b = (c974 a b) := tc_cong a b (p37097 a b) (p10846 a b) rfl
theorem p37099 : (c974 a b) * TCGen.eval a b TCGen.B = (c2846 a b) := tc_inv a b (p37098 a b)
theorem p37100 : (c2846 a b) = (c3359 a b) := tc_sym (p37086 a b)
theorem p37101 : (c2846 a b) * TCGen.eval a b TCGen.B = (c3388 a b) := tc_cong a b (p37100 a b) (p26006 a b) rfl
theorem p37102 : (c3388 a b) * TCGen.eval a b TCGen.b = (c2846 a b) := tc_inv a b (p37101 a b)
theorem p37103 : (c2302 a b) * TCGen.eval a b TCGen.A = (c1275 a b) := tc_cong a b rfl (p36672 a b) (p37096 a b)
theorem p37104 : (c1275 a b) * TCGen.eval a b TCGen.a = (c2302 a b) := tc_inv a b (p37103 a b)
theorem p37105 : (c2302 a b) = (c3391 a b) := tc_sym (p37089 a b)
theorem p37106 : (c2301 a b) = (c3431 a b) := tc_col a b (p37105 a b) (p7297 a b) (p11075 a b)
theorem p37107 : (c3431 a b) = (c2301 a b) := tc_sym (p37106 a b)
theorem p37108 : (c2562 a b) = (c3479 a b) := tc_sym (p37092 a b)
theorem p37109 : (c7296 a b) = (c3478 a b) := tc_col a b (p37108 a b) (p31773 a b) (p11212 a b)
theorem p37110 : (c3478 a b) = (c7296 a b) := tc_sym (p37109 a b)
theorem p37111 : (c7296 a b) = (c3478 a b) := tc_sym (p37110 a b)
theorem p37112 : (c2562 a b) = (c3479 a b) := tc_sym (p37092 a b)
theorem p37113 : (c1507 a b) = (c7208 a b) := tc_col a b (p37112 a b) (p8395 a b) (p30958 a b)
theorem p37114 : (c7208 a b) = (c1507 a b) := tc_sym (p37113 a b)
theorem p37115 : (c2302 a b) * TCGen.eval a b TCGen.A = (c1275 a b) := tc_inv a b (p37104 a b)
theorem p37116 : (c1275 a b) = (c2847 a b) := tc_sym (p37096 a b)
theorem p37117 : (c1275 a b) * TCGen.eval a b TCGen.A = (c2846 a b) := tc_cong a b (p37116 a b) (p9385 a b) rfl
theorem p37118 : (c2846 a b) * TCGen.eval a b TCGen.a = (c1275 a b) := tc_inv a b (p37117 a b)
theorem p37119 : (c2301 a b) = (c3431 a b) := tc_sym (p37107 a b)
theorem p37120 : (c2300 a b) = (c3432 a b) := tc_col a b (p37119 a b) (p7295 a b) (p11077 a b)
theorem p37121 : (c3432 a b) = (c2300 a b) := tc_sym (p37120 a b)
theorem p37122 : (c3478 a b) = (c7296 a b) := tc_sym (p37111 a b)
theorem p37123 : (c3478 a b) * TCGen.eval a b TCGen.A = (c2562 a b) := tc_cong a b (p37122 a b) (p31774 a b) rfl
theorem p37124 : (c2562 a b) * TCGen.eval a b TCGen.a = (c3478 a b) := tc_inv a b (p37123 a b)
theorem p37125 : (c3478 a b) = (c7296 a b) := tc_sym (p37111 a b)
theorem p37126 : (c3478 a b) * TCGen.eval a b TCGen.b = (c7297 a b) := tc_cong a b (p37125 a b) (p31775 a b) rfl
theorem p37127 : (c7297 a b) * TCGen.eval a b TCGen.B = (c3478 a b) := tc_inv a b (p37126 a b)
theorem p37128 : (c1507 a b) = (c7208 a b) := tc_sym (p37114 a b)
theorem p37129 : (c1507 a b) * TCGen.eval a b TCGen.A = (c7209 a b) := tc_cong a b (p37128 a b) (p30955 a b) rfl
theorem p37130 : (c7209 a b) * TCGen.eval a b TCGen.a = (c1507 a b) := tc_inv a b (p37129 a b)
theorem p37131 : (c1507 a b) = (c7208 a b) := tc_sym (p37114 a b)
theorem p37132 : (c1506 a b) = (c7203 a b) := tc_col a b (p37131 a b) (p4538 a b) (p30954 a b)
theorem p37133 : (c7203 a b) = (c1506 a b) := tc_sym (p37132 a b)
theorem p37134 : (c2300 a b) = (c3432 a b) := tc_sym (p37121 a b)
theorem p37135 : (c2300 a b) * TCGen.eval a b TCGen.b = (c3433 a b) := tc_cong a b (p37134 a b) (p11079 a b) rfl
theorem p37136 : (c3433 a b) * TCGen.eval a b TCGen.B = (c2300 a b) := tc_inv a b (p37135 a b)
theorem p37137 : (c1506 a b) = (c7203 a b) := tc_sym (p37133 a b)
theorem p37138 : (c1506 a b) * TCGen.eval a b TCGen.a = (c7204 a b) := tc_cong a b (p37137 a b) (p30942 a b) rfl
theorem p37139 : (c7204 a b) * TCGen.eval a b TCGen.A = (c1506 a b) := tc_inv a b (p37138 a b)
theorem p37140 : (c1506 a b) = (c7203 a b) := tc_sym (p37133 a b)
theorem p37141 : (c1506 a b) * TCGen.eval a b TCGen.A = (c976 a b) := tc_cong a b (p37140 a b) (p30941 a b) rfl
theorem p37142 : (c976 a b) * TCGen.eval a b TCGen.a = (c1506 a b) := tc_inv a b (p37141 a b)
theorem p37143 : (c1806 a b) * TCGen.eval a b TCGen.B = (c7752 a b) := rfl
theorem p37144 : (c7752 a b) * TCGen.eval a b TCGen.b = (c1806 a b) := tc_inv a b (p37143 a b)
theorem p37145 : (c7752 a b) * TCGen.eval a b TCGen.a = (c2894 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p34678 a b)) (p5589 a b)) (p37143 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p9355 a b)) (p9345 a b)) (p9536 a b)) rfl
theorem p37146 : (c2894 a b) * TCGen.eval a b TCGen.A = (c7752 a b) := tc_inv a b (p37145 a b)
theorem p37147 : (c4980 a b) * TCGen.eval a b TCGen.a = (c7753 a b) := rfl
theorem p37148 : (c7753 a b) * TCGen.eval a b TCGen.A = (c4980 a b) := tc_inv a b (p37147 a b)
theorem p37149 : (c7753 a b) * TCGen.eval a b TCGen.B = (c7754 a b) := rfl
theorem p37151 : (c7754 a b) * TCGen.eval a b TCGen.a = (c7755 a b) := rfl
theorem p37152 : (c7755 a b) * TCGen.eval a b TCGen.A = (c7754 a b) := tc_inv a b (p37151 a b)
theorem p37153 : (c7755 a b) * TCGen.eval a b TCGen.a = (c2910 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9209 a b)) (p16758 a b)) (p17013 a b)) (p37147 a b)) (p37149 a b)) (p37151 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p9355 a b)) (p9345 a b)) (p9562 a b)) (p9576 a b)) rfl
theorem p37154 : (c2910 a b) * TCGen.eval a b TCGen.A = (c7755 a b) := tc_inv a b (p37153 a b)
theorem p37155 : (c3243 a b) * TCGen.eval a b TCGen.a = (c864 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9002 a b)) (p34645 a b)) (p15815 a b)) (p15764 a b)) (p3311 a b)) (p15847 a b)) (p18435 a b)) (p18419 a b)) (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8760 a b)) (p8779 a b)) rfl
theorem p37156 : (c3243 a b) = (c2560 a b) := tc_col_i a b (p37155 a b) (p8775 a b) rfl
theorem p37157 : (c2560 a b) = (c3243 a b) := tc_sym (p37156 a b)
theorem p37158 : (c3243 a b) = (c2560 a b) := tc_sym (p37157 a b)
theorem p37159 : (c2560 a b) = (c3243 a b) := tc_sym (p37158 a b)
theorem p37160 : (c2852 a b) = (c2942 a b) := tc_col a b (p37159 a b) (p9399 a b) (p18420 a b)
theorem p37161 : (c2942 a b) = (c2852 a b) := tc_sym (p37160 a b)
theorem p37162 : (c2852 a b) = (c2942 a b) := tc_sym (p37161 a b)
theorem p37163 : (c2944 a b) = (c3168 a b) := tc_col a b (p37162 a b) (p9653 a b) (p18416 a b)
theorem p37164 : (c3168 a b) = (c2944 a b) := tc_sym (p37163 a b)
theorem p37165 : (c2852 a b) = (c2942 a b) := tc_sym (p37161 a b)
theorem p37166 : (c2850 a b) = (c2941 a b) := tc_col a b (p37165 a b) (p9397 a b) (p9648 a b)
theorem p37167 : (c2941 a b) = (c2850 a b) := tc_sym (p37166 a b)
theorem p37168 : (c2852 a b) = (c2942 a b) := tc_sym (p37161 a b)
theorem p37169 : (c2946 a b) = (c2484 a b) := tc_col a b (p37168 a b) (p9659 a b) (p18436 a b)
theorem p37170 : (c2484 a b) = (c2946 a b) := tc_sym (p37169 a b)
theorem p37171 : (c2946 a b) = (c2484 a b) := tc_sym (p37170 a b)
theorem p37172 : (c2944 a b) = (c3168 a b) := tc_sym (p37164 a b)
theorem p37173 : (c2851 a b) = (c3154 a b) := tc_col a b (p37172 a b) (p29086 a b) (p20962 a b)
theorem p37174 : (c3154 a b) = (c2851 a b) := tc_sym (p37173 a b)
theorem p37175 : (c2944 a b) = (c3168 a b) := tc_sym (p37164 a b)
theorem p37176 : (c2944 a b) * TCGen.eval a b TCGen.b = (c3169 a b) := tc_cong a b (p37175 a b) (p10325 a b) rfl
theorem p37177 : (c3169 a b) * TCGen.eval a b TCGen.B = (c2944 a b) := tc_inv a b (p37176 a b)
theorem p37178 : (c2850 a b) = (c2941 a b) := tc_sym (p37167 a b)
theorem p37179 : (c2947 a b) = (c462 a b) := tc_col a b (p37178 a b) (p9662 a b) (p18398 a b)
theorem p37180 : (c462 a b) = (c2947 a b) := tc_sym (p37179 a b)
theorem p37181 : (c2947 a b) = (c462 a b) := tc_sym (p37180 a b)
theorem p37185 : (c2484 a b) = (c2946 a b) := tc_sym (p37171 a b)
theorem p37186 : (c2484 a b) * TCGen.eval a b TCGen.b = (c2852 a b) := tc_cong a b (p37185 a b) (p9660 a b) rfl
theorem p37187 : (c2852 a b) * TCGen.eval a b TCGen.B = (c2484 a b) := tc_inv a b (p37186 a b)
theorem p37188 : (c2851 a b) = (c3154 a b) := tc_sym (p37174 a b)
theorem p37189 : (c2851 a b) * TCGen.eval a b TCGen.B = (c3282 a b) := tc_cong a b (p37188 a b) (p10650 a b) rfl
theorem p37190 : (c3282 a b) * TCGen.eval a b TCGen.b = (c2851 a b) := tc_inv a b (p37189 a b)
theorem p37191 : (c462 a b) = (c2947 a b) := tc_sym (p37181 a b)
theorem p37192 : (c462 a b) * TCGen.eval a b TCGen.B = (c2850 a b) := tc_cong a b (p37191 a b) (p9663 a b) rfl
theorem p37193 : (c2850 a b) * TCGen.eval a b TCGen.b = (c462 a b) := tc_inv a b (p37192 a b)
theorem p37194 : (c2918 a b) * TCGen.eval a b TCGen.B = (c7756 a b) := rfl
theorem p37195 : (c7756 a b) * TCGen.eval a b TCGen.b = (c2918 a b) := tc_inv a b (p37194 a b)
theorem p37196 : (c7756 a b) * TCGen.eval a b TCGen.a = (c7757 a b) := rfl
theorem p37198 : (c7757 a b) * TCGen.eval a b TCGen.a = (c7758 a b) := rfl
theorem p37199 : (c7758 a b) * TCGen.eval a b TCGen.A = (c7757 a b) := tc_inv a b (p37198 a b)
theorem p37200 : (c7758 a b) * TCGen.eval a b TCGen.a = (c7759 a b) := rfl
theorem p37201 : (c7759 a b) * TCGen.eval a b TCGen.A = (c7758 a b) := tc_inv a b (p37200 a b)
theorem p37202 : (c7759 a b) * TCGen.eval a b TCGen.B = (c7760 a b) := rfl
theorem p37203 : (c7760 a b) * TCGen.eval a b TCGen.b = (c7759 a b) := tc_inv a b (p37202 a b)
theorem p37204 : (c7760 a b) * TCGen.eval a b TCGen.a = (c2905 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9209 a b)) (p13278 a b)) (p9448 a b)) (p9450 a b)) (p36675 a b)) (p19930 a b)) (p37194 a b)) (p37196 a b)) (p37198 a b)) (p37200 a b)) (p37202 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p9355 a b)) (p9345 a b)) (p9562 a b)) rfl
theorem p37205 : (c2905 a b) * TCGen.eval a b TCGen.A = (c7760 a b) := tc_inv a b (p37204 a b)
theorem p37206 : (c2976 a b) * TCGen.eval a b TCGen.b = (c7761 a b) := rfl
theorem p37207 : (c7761 a b) * TCGen.eval a b TCGen.B = (c2976 a b) := tc_inv a b (p37206 a b)
theorem p37208 : (c7761 a b) * TCGen.eval a b TCGen.A = (c7762 a b) := rfl
theorem p37209 : (c7762 a b) * TCGen.eval a b TCGen.a = (c7761 a b) := tc_inv a b (p37208 a b)
theorem p37210 : (c7761 a b) * TCGen.eval a b TCGen.a = (c4520 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9209 a b)) (p13295 a b)) (p9478 a b)) (p9477 a b)) (p13291 a b)) (p37206 a b)) (p37208 a b)) (p37209 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p34678 a b)) (p34674 a b)) (p6003 a b)) (p6002 a b)) (p21474 a b)) rfl
theorem p37211 : (c4520 a b) * TCGen.eval a b TCGen.A = (c7761 a b) := tc_inv a b (p37210 a b)
theorem p37212 : (c2885 a b) * TCGen.eval a b TCGen.b = (c7763 a b) := rfl
theorem p37213 : (c7763 a b) * TCGen.eval a b TCGen.B = (c2885 a b) := tc_inv a b (p37212 a b)
theorem p37214 : (c7763 a b) * TCGen.eval a b TCGen.a = (c7764 a b) := rfl
theorem p37215 : (c7764 a b) * TCGen.eval a b TCGen.A = (c7763 a b) := tc_inv a b (p37214 a b)
theorem p37216 : (c7764 a b) * TCGen.eval a b TCGen.a = (c7765 a b) := rfl
theorem p37217 : (c7765 a b) * TCGen.eval a b TCGen.A = (c7764 a b) := tc_inv a b (p37216 a b)
theorem p37218 : (c7765 a b) * TCGen.eval a b TCGen.b = (c5400 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9209 a b)) (p13295 a b)) (p37212 a b)) (p37214 a b)) (p37216 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8760 a b)) (p8779 a b)) (p8775 a b)) (p20838 a b)) (p20817 a b)) (p20800 a b)) (p20768 a b)) (p20766 a b)) (p20764 a b)) rfl
theorem p37219 : (c5400 a b) * TCGen.eval a b TCGen.B = (c7765 a b) := tc_inv a b (p37218 a b)
theorem p37220 : (c4979 a b) * TCGen.eval a b TCGen.a = (c5504 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9209 a b)) (p16758 a b)) (p16756 a b)) (p16755 a b)) (p17013 a b)) (p17011 a b)) (p17009 a b)) (p17008 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9002 a b)) (p13302 a b)) (p8800 a b)) (p8799 a b)) (p21546 a b)) rfl
theorem p37221 : (c4979 a b) = (c6341 a b) := tc_col_i a b (p37220 a b) (p25118 a b) rfl
theorem p37222 : (c6341 a b) = (c4979 a b) := tc_sym (p37221 a b)
theorem p37223 : (c4979 a b) = (c6341 a b) := tc_sym (p37222 a b)
theorem p37224 : (c4979 a b) * TCGen.eval a b TCGen.a = (c5504 a b) := tc_cong a b (p37223 a b) (p25117 a b) rfl
theorem p37225 : (c5504 a b) * TCGen.eval a b TCGen.A = (c4979 a b) := tc_inv a b (p37224 a b)
theorem p37226 : (c4979 a b) = (c6341 a b) := tc_sym (p37222 a b)
theorem p37227 : (c4978 a b) = (c6340 a b) := tc_col a b (p37226 a b) (p17009 a b) (p25116 a b)
theorem p37228 : (c6340 a b) = (c4978 a b) := tc_sym (p37227 a b)
theorem p37229 : (c4978 a b) = (c6340 a b) := tc_sym (p37228 a b)
theorem p37230 : (c4978 a b) * TCGen.eval a b TCGen.b = (c6339 a b) := tc_cong a b (p37229 a b) (p25114 a b) rfl
theorem p37232 : (c4896 a b) * TCGen.eval a b TCGen.B = (c7766 a b) := rfl
theorem p37233 : (c7766 a b) * TCGen.eval a b TCGen.b = (c4896 a b) := tc_inv a b (p37232 a b)
theorem p37234 : (c7766 a b) * TCGen.eval a b TCGen.a = (c7767 a b) := rfl
theorem p37236 : (c7767 a b) * TCGen.eval a b TCGen.a = (c7768 a b) := rfl
theorem p37238 : (c7768 a b) * TCGen.eval a b TCGen.B = (c7769 a b) := rfl
theorem p37240 : (c7769 a b) * TCGen.eval a b TCGen.B = (c7770 a b) := rfl
theorem p37241 : (c7770 a b) * TCGen.eval a b TCGen.b = (c7769 a b) := tc_inv a b (p37240 a b)
theorem p37242 : (c7770 a b) * TCGen.eval a b TCGen.a = (c7771 a b) := rfl
theorem p37243 : (c7771 a b) * TCGen.eval a b TCGen.A = (c7770 a b) := tc_inv a b (p37242 a b)
theorem p37244 : (c7771 a b) * TCGen.eval a b TCGen.a = (c7772 a b) := rfl
theorem p37245 : (c7772 a b) * TCGen.eval a b TCGen.A = (c7771 a b) := tc_inv a b (p37244 a b)
theorem p37246 : (c7772 a b) * TCGen.eval a b TCGen.B = (c832 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9209 a b)) (p16758 a b)) (p37232 a b)) (p37234 a b)) (p37236 a b)) (p37238 a b)) (p37240 a b)) (p37242 a b)) (p37244 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p9355 a b)) (p9198 a b)) (p8775 a b)) (p20838 a b)) (p2453 a b)) rfl
theorem p37247 : (c832 a b) * TCGen.eval a b TCGen.b = (c7772 a b) := tc_inv a b (p37246 a b)
theorem p37248 : (c3500 a b) * TCGen.eval a b TCGen.B = (c7773 a b) := rfl
theorem p37249 : (c7773 a b) * TCGen.eval a b TCGen.b = (c3500 a b) := tc_inv a b (p37248 a b)
theorem p37250 : (c7773 a b) * TCGen.eval a b TCGen.a = (c7774 a b) := rfl
theorem p37251 : (c7774 a b) * TCGen.eval a b TCGen.A = (c7773 a b) := tc_inv a b (p37250 a b)
theorem p37252 : (c7774 a b) * TCGen.eval a b TCGen.b = (c7775 a b) := rfl
theorem p37253 : (c7775 a b) * TCGen.eval a b TCGen.B = (c7774 a b) := tc_inv a b (p37252 a b)
theorem p37254 : (c7775 a b) * TCGen.eval a b TCGen.a = (c7776 a b) := rfl
theorem p37255 : (c7776 a b) * TCGen.eval a b TCGen.A = (c7775 a b) := tc_inv a b (p37254 a b)
theorem p37256 : (c7776 a b) * TCGen.eval a b TCGen.B = (c7777 a b) := rfl
theorem p37257 : (c7777 a b) * TCGen.eval a b TCGen.b = (c7776 a b) := tc_inv a b (p37256 a b)
theorem p37258 : (c7777 a b) * TCGen.eval a b TCGen.a = (c2890 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9002 a b)) (p8866 a b)) (p8638 a b)) (p8943 a b)) (p8953 a b)) (p21737 a b)) (p37248 a b)) (p37250 a b)) (p37252 a b)) (p37254 a b)) (p37256 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p9355 a b)) (p9345 a b)) (p9526 a b)) rfl
theorem p37259 : (c2890 a b) * TCGen.eval a b TCGen.A = (c7777 a b) := tc_inv a b (p37258 a b)
theorem p37260 : (c6039 a b) * TCGen.eval a b TCGen.b = (c7778 a b) := rfl
theorem p37261 : (c7778 a b) * TCGen.eval a b TCGen.B = (c6039 a b) := tc_inv a b (p37260 a b)
theorem p37262 : (c7778 a b) * TCGen.eval a b TCGen.A = (c7779 a b) := rfl
theorem p37263 : (c7779 a b) * TCGen.eval a b TCGen.a = (c7778 a b) := tc_inv a b (p37262 a b)
theorem p37264 : (c7779 a b) * TCGen.eval a b TCGen.b = (c4105 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9002 a b)) (p13302 a b)) (p21546 a b)) (p24204 a b)) (p37260 a b)) (p37262 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8760 a b)) (p139 a b)) (p1555 a b)) (p1618 a b)) (p1614 a b)) (p12045 a b)) (p12052 a b)) (p14002 a b)) rfl
theorem p37265 : (c4105 a b) * TCGen.eval a b TCGen.B = (c7779 a b) := tc_inv a b (p37264 a b)
theorem p37266 : (c6019 a b) * TCGen.eval a b TCGen.a = (c7780 a b) := rfl
theorem p37268 : (c7780 a b) * TCGen.eval a b TCGen.b = (c7781 a b) := rfl
theorem p37270 : (c7781 a b) * TCGen.eval a b TCGen.A = (c7782 a b) := rfl
theorem p37272 : (c7782 a b) * TCGen.eval a b TCGen.B = (c7783 a b) := rfl
theorem p37274 : (c7783 a b) * TCGen.eval a b TCGen.a = (c2842 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9002 a b)) (p13302 a b)) (p8801 a b)) (p8803 a b)) (p23893 a b)) (p23891 a b)) (p24116 a b)) (p37266 a b)) (p37268 a b)) (p37270 a b)) (p37272 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p9355 a b)) (p9364 a b)) (p9372 a b)) rfl
theorem p37275 : (c2842 a b) * TCGen.eval a b TCGen.A = (c7783 a b) := tc_inv a b (p37274 a b)
theorem p37276 : (c1807 a b) * TCGen.eval a b TCGen.b = (c7784 a b) := rfl
theorem p37277 : (c7784 a b) * TCGen.eval a b TCGen.B = (c1807 a b) := tc_inv a b (p37276 a b)
theorem p37278 : (c7784 a b) * TCGen.eval a b TCGen.b = (c7785 a b) := rfl
theorem p37279 : (c7785 a b) * TCGen.eval a b TCGen.B = (c7784 a b) := tc_inv a b (p37278 a b)
theorem p37280 : (c7785 a b) * TCGen.eval a b TCGen.a = (c7786 a b) := rfl
theorem p37281 : (c7786 a b) * TCGen.eval a b TCGen.A = (c7785 a b) := tc_inv a b (p37280 a b)
theorem p37282 : (c7786 a b) * TCGen.eval a b TCGen.b = (c2889 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8987 a b)) (p9002 a b)) (p34645 a b)) (p5587 a b)) (p5589 a b)) (p5591 a b)) (p37276 a b)) (p37278 a b)) (p37280 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c299 a b)) (p8760 a b)) (p8779 a b)) (p9197 a b)) (p9345 a b)) (p9526 a b)) (p9524 a b)) rfl
theorem p37283 : (c2889 a b) * TCGen.eval a b TCGen.B = (c7786 a b) := tc_inv a b (p37282 a b)
theorem p37284 : (c2894 a b) * TCGen.eval a b TCGen.a = (c7787 a b) := rfl
theorem p37285 : (c7787 a b) * TCGen.eval a b TCGen.A = (c2894 a b) := tc_inv a b (p37284 a b)
theorem p37287 : (c7752 a b) * TCGen.eval a b TCGen.B = (c7788 a b) := rfl
theorem p37288 : (c7788 a b) * TCGen.eval a b TCGen.b = (c7752 a b) := tc_inv a b (p37287 a b)
theorem p37290 : (c7328 a b) * TCGen.eval a b TCGen.b = (c2918 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A] [TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p9355 a b)) (p9364 a b)) (p9366 a b)) (p31929 a b)) (path_step a b (path_step a b (path_nil a b (c300 a b)) (p9448 a b)) (p9594 a b)) rfl
theorem p37291 : (c7328 a b) = (c7756 a b) := tc_col_i a b (p37290 a b) (p37194 a b) rfl
theorem p37292 : (c7756 a b) = (c7328 a b) := tc_sym (p37291 a b)
theorem p37293 : (c7328 a b) = (c7756 a b) := tc_sym (p37292 a b)
theorem p37294 : (c7328 a b) * TCGen.eval a b TCGen.a = (c7757 a b) := tc_cong a b (p37293 a b) (p37196 a b) rfl
theorem p37295 : (c7757 a b) * TCGen.eval a b TCGen.A = (c7328 a b) := tc_inv a b (p37294 a b)
theorem p37296 : (c7328 a b) = (c7756 a b) := tc_sym (p37292 a b)
theorem p37297 : (c7328 a b) * TCGen.eval a b TCGen.b = (c2918 a b) := tc_cong a b (p37296 a b) (p37195 a b) rfl
theorem p37298 : (c2918 a b) * TCGen.eval a b TCGen.B = (c7328 a b) := tc_inv a b (p37297 a b)
theorem p37299 : (c2740 a b) * TCGen.eval a b TCGen.a = (c6439 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p8987 a b)) (p9002 a b)) (p8866 a b)) (p8459 a b)) (p9077 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p9448 a b)) (p9594 a b)) (p19929 a b)) (p11754 a b)) (p25869 a b)) rfl
theorem p37300 : (c6439 a b) * TCGen.eval a b TCGen.A = (c2740 a b) := tc_inv a b (p37299 a b)
theorem p37301 : (c6268 a b) * TCGen.eval a b TCGen.b = (c1441 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p9355 a b)) (p9198 a b)) (p2532 a b)) (p9169 a b)) (p9468 a b)) (p24828 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p9448 a b)) (p9642 a b)) (p25334 a b)) (p4325 a b)) rfl
theorem p37302 : (c1441 a b) * TCGen.eval a b TCGen.B = (c6268 a b) := tc_inv a b (p37301 a b)
theorem p37303 : (c6267 a b) * TCGen.eval a b TCGen.B = (c1442 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p8760 a b)) (p8779 a b)) (p2532 a b)) (p9328 a b)) (p9471 a b)) (p24828 a b)) (p24826 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p792 a b)) (p16582 a b)) (p25334 a b)) rfl
theorem p37304 : (c6267 a b) = (c4907 a b) := tc_col_i a b (p37303 a b) (p25336 a b) rfl
theorem p37305 : (c4907 a b) = (c6267 a b) := tc_sym (p37304 a b)
theorem p37306 : (c6267 a b) = (c4907 a b) := tc_sym (p37305 a b)
theorem p37307 : (c4907 a b) = (c6267 a b) := tc_sym (p37306 a b)
theorem p37308 : (c4905 a b) = (c6266 a b) := tc_col a b (p37307 a b) (p16782 a b) (p24824 a b)
theorem p37309 : (c6266 a b) = (c4905 a b) := tc_sym (p37308 a b)
theorem p37310 : (c4907 a b) = (c6267 a b) := tc_sym (p37306 a b)
theorem p37311 : (c4907 a b) * TCGen.eval a b TCGen.b = (c6268 a b) := tc_cong a b (p37310 a b) (p24825 a b) rfl
theorem p37312 : (c6268 a b) * TCGen.eval a b TCGen.B = (c4907 a b) := tc_inv a b (p37311 a b)
theorem p37313 : (c4905 a b) = (c6266 a b) := tc_sym (p37309 a b)
theorem p37314 : (c4905 a b) * TCGen.eval a b TCGen.B = (c6265 a b) := tc_cong a b (p37313 a b) (p24822 a b) rfl
theorem p37315 : (c6265 a b) * TCGen.eval a b TCGen.b = (c4905 a b) := tc_inv a b (p37314 a b)
theorem p37316 : (c2884 a b) * TCGen.eval a b TCGen.b = (c7789 a b) := rfl
theorem p37317 : (c7789 a b) * TCGen.eval a b TCGen.B = (c2884 a b) := tc_inv a b (p37316 a b)
theorem p37318 : (c7789 a b) * TCGen.eval a b TCGen.a = (c7790 a b) := rfl
theorem p37319 : (c7790 a b) * TCGen.eval a b TCGen.A = (c7789 a b) := tc_inv a b (p37318 a b)
theorem p37320 : (c7790 a b) * TCGen.eval a b TCGen.a = (c7791 a b) := rfl
theorem p37321 : (c7791 a b) * TCGen.eval a b TCGen.A = (c7790 a b) := tc_inv a b (p37320 a b)
theorem p37322 : (c7791 a b) * TCGen.eval a b TCGen.a = (c4883 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p8987 a b)) (p9209 a b)) (p13295 a b)) (p13291 a b)) (p29178 a b)) (p9475 a b)) (p37316 a b)) (p37318 a b)) (p37320 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p9448 a b)) (p9594 a b)) (p19929 a b)) (p36674 a b)) (p16725 a b)) rfl
theorem p37323 : (c4883 a b) * TCGen.eval a b TCGen.A = (c7791 a b) := tc_inv a b (p37322 a b)
theorem p37324 : (c7753 a b) * TCGen.eval a b TCGen.a = (c4894 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p8987 a b)) (p9209 a b)) (p16758 a b)) (p17013 a b)) (p37147 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p792 a b)) (p9415 a b)) (p278 a b)) (p13266 a b)) (p796 a b)) (p798 a b)) (p4977 a b)) (p4974 a b)) (p16751 a b)) rfl
theorem p37325 : (c7753 a b) = (c4895 a b) := tc_col_i a b (p37324 a b) (p16753 a b) rfl
theorem p37326 : (c4895 a b) = (c7753 a b) := tc_sym (p37325 a b)
theorem p37327 : (c7753 a b) = (c4895 a b) := tc_sym (p37326 a b)
theorem p37328 : (c4895 a b) = (c7753 a b) := tc_sym (p37327 a b)
theorem p37329 : (c4895 a b) * TCGen.eval a b TCGen.A = (c4980 a b) := tc_cong a b (p37328 a b) (p37148 a b) rfl
theorem p37330 : (c4980 a b) * TCGen.eval a b TCGen.a = (c4895 a b) := tc_inv a b (p37329 a b)
theorem p37331 : (c4895 a b) = (c7753 a b) := tc_sym (p37327 a b)
theorem p37332 : (c4895 a b) * TCGen.eval a b TCGen.B = (c7754 a b) := tc_cong a b (p37331 a b) (p37149 a b) rfl
theorem p37333 : (c7754 a b) * TCGen.eval a b TCGen.b = (c4895 a b) := tc_inv a b (p37332 a b)
theorem p37334 : (c4635 a b) * TCGen.eval a b TCGen.b = (c7792 a b) := rfl
theorem p37335 : (c7792 a b) * TCGen.eval a b TCGen.B = (c4635 a b) := tc_inv a b (p37334 a b)
theorem p37336 : (c7792 a b) * TCGen.eval a b TCGen.a = (c7793 a b) := rfl
theorem p37337 : (c7793 a b) * TCGen.eval a b TCGen.A = (c7792 a b) := tc_inv a b (p37336 a b)
theorem p37338 : (c7793 a b) * TCGen.eval a b TCGen.a = (c7794 a b) := rfl
theorem p37339 : (c7794 a b) * TCGen.eval a b TCGen.A = (c7793 a b) := tc_inv a b (p37338 a b)
theorem p37340 : (c7794 a b) * TCGen.eval a b TCGen.b = (c7795 a b) := rfl
theorem p37341 : (c7795 a b) * TCGen.eval a b TCGen.B = (c7794 a b) := tc_inv a b (p37340 a b)
theorem p37342 : (c7795 a b) * TCGen.eval a b TCGen.b = (c1443 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p8987 a b)) (p9002 a b)) (p34645 a b)) (p15815 a b)) (p15327 a b)) (p16019 a b)) (p37334 a b)) (p37336 a b)) (p37338 a b)) (p37340 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p9448 a b)) (p9642 a b)) (p25334 a b)) (p4326 a b)) rfl
theorem p37343 : (c1443 a b) * TCGen.eval a b TCGen.B = (c7795 a b) := tc_inv a b (p37342 a b)
theorem p37344 : (c7752 a b) * TCGen.eval a b TCGen.A = (c7796 a b) := rfl
theorem p37345 : (c7796 a b) * TCGen.eval a b TCGen.a = (c7752 a b) := tc_inv a b (p37344 a b)
theorem p37347 : (c4499 a b) * TCGen.eval a b TCGen.B = (c7797 a b) := rfl
theorem p37348 : (c7797 a b) * TCGen.eval a b TCGen.b = (c4499 a b) := tc_inv a b (p37347 a b)
theorem p37349 : (c7797 a b) * TCGen.eval a b TCGen.a = (c7798 a b) := rfl
theorem p37351 : (c7798 a b) * TCGen.eval a b TCGen.a = (c7799 a b) := rfl
theorem p37353 : (c7799 a b) * TCGen.eval a b TCGen.B = (c1444 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p8987 a b)) (p34678 a b)) (p5588 a b)) (p15815 a b)) (p15327 a b)) (p15325 a b)) (p37347 a b)) (p37349 a b)) (p37351 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p792 a b)) (p16582 a b)) (p25334 a b)) (p4326 a b)) (p4328 a b)) rfl
theorem p37355 : (c5978 a b) * TCGen.eval a b TCGen.b = (c7800 a b) := rfl
theorem p37357 : (c7800 a b) * TCGen.eval a b TCGen.a = (c7801 a b) := rfl
theorem p37359 : (c7801 a b) * TCGen.eval a b TCGen.B = (c7802 a b) := rfl
theorem p37361 : (c7802 a b) * TCGen.eval a b TCGen.a = (c7803 a b) := rfl
theorem p37363 : (c7803 a b) * TCGen.eval a b TCGen.b = (c2038 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p9355 a b)) (p9364 a b)) (p9372 a b)) (p23955 a b)) (p37355 a b)) (p37357 a b)) (p37359 a b)) (p37361 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p792 a b)) (p9415 a b)) (p31088 a b)) (p6514 a b)) (p20181 a b)) (p6459 a b)) rfl
theorem p37364 : (c2038 a b) * TCGen.eval a b TCGen.B = (c7803 a b) := tc_inv a b (p37363 a b)
theorem p37365 : (c7787 a b) * TCGen.eval a b TCGen.b = (c7804 a b) := rfl
theorem p37367 : (c7804 a b) * TCGen.eval a b TCGen.A = (c7805 a b) := rfl
theorem p37369 : (c7805 a b) * TCGen.eval a b TCGen.b = (c7806 a b) := rfl
theorem p37371 : (c7806 a b) * TCGen.eval a b TCGen.a = (c7807 a b) := rfl
theorem p37373 : (c7807 a b) * TCGen.eval a b TCGen.b = (c7808 a b) := rfl
theorem p37374 : (c7808 a b) * TCGen.eval a b TCGen.B = (c7807 a b) := tc_inv a b (p37373 a b)
theorem p37375 : (c7808 a b) * TCGen.eval a b TCGen.A = (c7809 a b) := rfl
theorem p37376 : (c7809 a b) * TCGen.eval a b TCGen.a = (c7808 a b) := tc_inv a b (p37375 a b)
theorem p37377 : (c7809 a b) * TCGen.eval a b TCGen.b = (c7791 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p9355 a b)) (p9345 a b)) (p9536 a b)) (p37284 a b)) (p37365 a b)) (p37367 a b)) (p37369 a b)) (p37371 a b)) (p37373 a b)) (p37375 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p9448 a b)) (p9450 a b)) (p16725 a b)) (p37323 a b)) rfl
theorem p37378 : (c7791 a b) * TCGen.eval a b TCGen.B = (c7809 a b) := tc_inv a b (p37377 a b)
theorem p37379 : (c2890 a b) * TCGen.eval a b TCGen.a = (c7810 a b) := rfl
theorem p37380 : (c7810 a b) * TCGen.eval a b TCGen.A = (c2890 a b) := tc_inv a b (p37379 a b)
theorem p37381 : (c7810 a b) * TCGen.eval a b TCGen.b = (c7811 a b) := rfl
theorem p37382 : (c7811 a b) * TCGen.eval a b TCGen.B = (c7810 a b) := tc_inv a b (p37381 a b)
theorem p37383 : (c7811 a b) * TCGen.eval a b TCGen.A = (c7812 a b) := rfl
theorem p37384 : (c7812 a b) * TCGen.eval a b TCGen.a = (c7811 a b) := tc_inv a b (p37383 a b)
theorem p37385 : (c7812 a b) * TCGen.eval a b TCGen.B = (c7813 a b) := rfl
theorem p37386 : (c7813 a b) * TCGen.eval a b TCGen.b = (c7812 a b) := tc_inv a b (p37385 a b)
theorem p37387 : (c7813 a b) * TCGen.eval a b TCGen.a = (c7814 a b) := rfl
theorem p37388 : (c7814 a b) * TCGen.eval a b TCGen.A = (c7813 a b) := tc_inv a b (p37387 a b)
theorem p37389 : (c7814 a b) * TCGen.eval a b TCGen.b = (c7815 a b) := rfl
theorem p37390 : (c7815 a b) * TCGen.eval a b TCGen.B = (c7814 a b) := tc_inv a b (p37389 a b)
theorem p37391 : (c7815 a b) * TCGen.eval a b TCGen.A = (c4807 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p9355 a b)) (p9345 a b)) (p9526 a b)) (p37379 a b)) (p37381 a b)) (p37383 a b)) (p37385 a b)) (p37387 a b)) (p37389 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p792 a b)) (p794 a b)) (p16405 a b)) (p16495 a b)) (p16493 a b)) rfl
theorem p37392 : (c4807 a b) * TCGen.eval a b TCGen.a = (c7815 a b) := tc_inv a b (p37391 a b)
theorem p37393 : (c7327 a b) * TCGen.eval a b TCGen.B = (c2917 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p791 a b)) (p8760 a b)) (p8779 a b)) (p9197 a b)) (p9364 a b)) (p9372 a b)) (p11685 a b)) (p9369 a b)) (p31929 a b)) (p31927 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c300 a b)) (p792 a b)) (p16582 a b)) (p9641 a b)) (p9594 a b)) (p9592 a b)) rfl
theorem p37394 : (c2917 a b) * TCGen.eval a b TCGen.b = (c7327 a b) := tc_inv a b (p37393 a b)
theorem p37395 : (c4887 a b) * TCGen.eval a b TCGen.b = (c1923 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p13265 a b)) (p21369 a b)) (p1444 a b)) (p21374 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p793 a b)) (p13279 a b)) (p9210 a b)) (p34678 a b)) (p34674 a b)) (p6003 a b)) rfl
theorem p37396 : (c4887 a b) = (c1922 a b) := tc_col_i a b (p37395 a b) (p6001 a b) rfl
theorem p37397 : (c1922 a b) = (c4887 a b) := tc_sym (p37396 a b)
theorem p37398 : (c4887 a b) = (c1922 a b) := tc_sym (p37397 a b)
theorem p37399 : (c1922 a b) = (c4887 a b) := tc_sym (p37398 a b)
theorem p37400 : (c1921 a b) = (c4888 a b) := tc_col a b (p37399 a b) (p5999 a b) (p16737 a b)
theorem p37401 : (c4888 a b) = (c1921 a b) := tc_sym (p37400 a b)
theorem p37402 : (c1922 a b) = (c4887 a b) := tc_sym (p37398 a b)
theorem p37403 : (c1922 a b) * TCGen.eval a b TCGen.A = (c514 a b) := tc_cong a b (p37402 a b) (p21375 a b) rfl
theorem p37404 : (c514 a b) * TCGen.eval a b TCGen.a = (c1922 a b) := tc_inv a b (p37403 a b)
theorem p37405 : (c1921 a b) = (c4888 a b) := tc_sym (p37401 a b)
theorem p37406 : (c1921 a b) * TCGen.eval a b TCGen.b = (c4889 a b) := tc_cong a b (p37405 a b) (p16739 a b) rfl
theorem p37407 : (c4889 a b) * TCGen.eval a b TCGen.B = (c1921 a b) := tc_inv a b (p37406 a b)
theorem p37408 : (c4702 a b) * TCGen.eval a b TCGen.A = (c7816 a b) := rfl
theorem p37409 : (c7816 a b) * TCGen.eval a b TCGen.a = (c4702 a b) := tc_inv a b (p37408 a b)
theorem p37411 : (c4897 a b) * TCGen.eval a b TCGen.b = (c7325 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p796 a b)) (p16193 a b)) (p16759 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p793 a b)) (p9448 a b)) (p9594 a b)) (p37298 a b)) (p31927 a b)) (p31925 a b)) (p31923 a b)) rfl
theorem p37412 : (c7325 a b) * TCGen.eval a b TCGen.B = (c4897 a b) := tc_inv a b (p37411 a b)
theorem p37413 : (c4897 a b) * TCGen.eval a b TCGen.B = (c7817 a b) := rfl
theorem p37414 : (c7817 a b) * TCGen.eval a b TCGen.b = (c4897 a b) := tc_inv a b (p37413 a b)
theorem p37415 : (c7817 a b) * TCGen.eval a b TCGen.B = (c7326 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p16405 a b)) (p16196 a b)) (p16759 a b)) (p37413 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p16582 a b)) (p9641 a b)) (p9594 a b)) (p9592 a b)) (p37394 a b)) (p31925 a b)) rfl
theorem p37417 : (c4873 a b) * TCGen.eval a b TCGen.a = (c7818 a b) := rfl
theorem p37419 : (c7818 a b) * TCGen.eval a b TCGen.B = (c7819 a b) := rfl
theorem p37421 : (c7819 a b) * TCGen.eval a b TCGen.a = (c7820 a b) := rfl
theorem p37423 : (c7820 a b) * TCGen.eval a b TCGen.a = (c4841 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p13265 a b)) (p277 a b)) (p31088 a b)) (p31081 a b)) (p16697 a b)) (p37417 a b)) (p37419 a b)) (p37421 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p16582 a b)) (p25334 a b)) (p4326 a b)) (p36423 a b)) (p36429 a b)) (p16611 a b)) rfl
theorem p37425 : (c514 a b) * TCGen.eval a b TCGen.b = (c7821 a b) := rfl
theorem p37426 : (c7821 a b) * TCGen.eval a b TCGen.B = (c514 a b) := tc_inv a b (p37425 a b)
theorem p37427 : (c7821 a b) * TCGen.eval a b TCGen.A = (c7822 a b) := rfl
theorem p37428 : (c7822 a b) * TCGen.eval a b TCGen.a = (c7821 a b) := tc_inv a b (p37427 a b)
theorem p37429 : (c7821 a b) * TCGen.eval a b TCGen.a = (c7823 a b) := rfl
theorem p37431 : (c7823 a b) * TCGen.eval a b TCGen.b = (c4808 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p13265 a b)) (p21369 a b)) (p21365 a b)) (p21366 a b)) (p1444 a b)) (p37425 a b)) (p37427 a b)) (p37428 a b)) (p37429 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p16405 a b)) (p16495 a b)) (p16875 a b)) (p16874 a b)) rfl
theorem p37432 : (c4808 a b) * TCGen.eval a b TCGen.B = (c7823 a b) := tc_inv a b (p37431 a b)
theorem p37433 : (c4725 a b) * TCGen.eval a b TCGen.b = (c3834 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p13265 a b)) (p21369 a b)) (p1445 a b)) (p1447 a b)) (p21353 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p793 a b)) (p9448 a b)) (p9594 a b)) (p19929 a b)) (p11754 a b)) (p37037 a b)) (p37033 a b)) (p12668 a b)) (p12666 a b)) rfl
theorem p37434 : (c4725 a b) = (c3901 a b) := tc_col_i a b (p37433 a b) (p37055 a b) rfl
theorem p37435 : (c3901 a b) = (c4725 a b) := tc_sym (p37434 a b)
theorem p37436 : (c4725 a b) = (c3901 a b) := tc_sym (p37435 a b)
theorem p37437 : (c3901 a b) = (c4725 a b) := tc_sym (p37436 a b)
theorem p37438 : (c3902 a b) = (c4726 a b) := tc_col a b (p37437 a b) (p12877 a b) (p16259 a b)
theorem p37439 : (c4726 a b) = (c3902 a b) := tc_sym (p37438 a b)
theorem p37440 : (c3901 a b) = (c4725 a b) := tc_sym (p37436 a b)
theorem p37441 : (c4788 a b) = (c517 a b) := tc_col a b (p37440 a b) (p29454 a b) (p21354 a b)
theorem p37442 : (c517 a b) = (c4788 a b) := tc_sym (p37441 a b)
theorem p37443 : (c4788 a b) = (c517 a b) := tc_sym (p37442 a b)
theorem p37444 : (c3902 a b) = (c4726 a b) := tc_sym (p37439 a b)
theorem p37445 : (c2258 a b) = (c4727 a b) := tc_col a b (p37444 a b) (p29451 a b) (p16261 a b)
theorem p37446 : (c4727 a b) = (c2258 a b) := tc_sym (p37445 a b)
theorem p37447 : (c517 a b) = (c4788 a b) := tc_sym (p37443 a b)
theorem p37448 : (c517 a b) * TCGen.eval a b TCGen.a = (c3901 a b) := tc_cong a b (p37447 a b) (p29455 a b) rfl
theorem p37449 : (c3901 a b) * TCGen.eval a b TCGen.A = (c517 a b) := tc_inv a b (p37448 a b)
theorem p37450 : (c517 a b) = (c4788 a b) := tc_sym (p37443 a b)
theorem p37451 : (c4816 a b) = (c4787 a b) := tc_col a b (p37450 a b) (p21359 a b) (p16444 a b)
theorem p37452 : (c4787 a b) = (c4816 a b) := tc_sym (p37451 a b)
theorem p37453 : (c4816 a b) = (c4787 a b) := tc_sym (p37452 a b)
theorem p37454 : (c2258 a b) = (c4727 a b) := tc_sym (p37446 a b)
theorem p37455 : (c4825 a b) = (c4728 a b) := tc_col a b (p37454 a b) (p16534 a b) (p16263 a b)
theorem p37456 : (c4728 a b) = (c4825 a b) := tc_sym (p37455 a b)
theorem p37457 : (c4825 a b) = (c4728 a b) := tc_sym (p37456 a b)
theorem p37458 : (c4787 a b) = (c4816 a b) := tc_sym (p37453 a b)
theorem p37459 : (c4786 a b) = (c4815 a b) := tc_col a b (p37458 a b) (p16442 a b) (p16511 a b)
theorem p37460 : (c4815 a b) = (c4786 a b) := tc_sym (p37459 a b)
theorem p37461 : (c4787 a b) = (c4816 a b) := tc_sym (p37453 a b)
theorem p37462 : (c4787 a b) * TCGen.eval a b TCGen.b = (c517 a b) := tc_cong a b (p37461 a b) (p21360 a b) rfl
theorem p37463 : (c517 a b) * TCGen.eval a b TCGen.B = (c4787 a b) := tc_inv a b (p37462 a b)
theorem p37464 : (c4728 a b) = (c4825 a b) := tc_sym (p37457 a b)
theorem p37465 : (c4728 a b) * TCGen.eval a b TCGen.A = (c2258 a b) := tc_cong a b (p37464 a b) (p16535 a b) rfl
theorem p37466 : (c2258 a b) * TCGen.eval a b TCGen.a = (c4728 a b) := tc_inv a b (p37465 a b)
theorem p37467 : (c4786 a b) = (c4815 a b) := tc_sym (p37460 a b)
theorem p37468 : (c4786 a b) * TCGen.eval a b TCGen.B = (c4814 a b) := tc_cong a b (p37467 a b) (p16509 a b) rfl
theorem p37469 : (c4814 a b) * TCGen.eval a b TCGen.b = (c4786 a b) := tc_inv a b (p37468 a b)
theorem p37470 : (c4003 a b) * TCGen.eval a b TCGen.b = (c7824 a b) := rfl
theorem p37471 : (c7824 a b) * TCGen.eval a b TCGen.B = (c4003 a b) := tc_inv a b (p37470 a b)
theorem p37472 : (c7824 a b) * TCGen.eval a b TCGen.a = (c7825 a b) := rfl
theorem p37474 : (c7825 a b) * TCGen.eval a b TCGen.B = (c7826 a b) := rfl
theorem p37475 : (c7826 a b) * TCGen.eval a b TCGen.b = (c7825 a b) := tc_inv a b (p37474 a b)
theorem p37476 : (c7826 a b) * TCGen.eval a b TCGen.a = (c7827 a b) := rfl
theorem p37477 : (c7827 a b) * TCGen.eval a b TCGen.A = (c7826 a b) := tc_inv a b (p37476 a b)
theorem p37478 : (c7827 a b) * TCGen.eval a b TCGen.b = (c7828 a b) := rfl
theorem p37479 : (c7828 a b) * TCGen.eval a b TCGen.B = (c7827 a b) := tc_inv a b (p37478 a b)
theorem p37480 : (c7828 a b) * TCGen.eval a b TCGen.a = (c1512 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p796 a b)) (p13589 a b)) (p13126 a b)) (p13595 a b)) (p37470 a b)) (p37472 a b)) (p37474 a b)) (p37476 a b)) (p37478 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p16582 a b)) (p25334 a b)) (p4325 a b)) (p4323 a b)) (p4587 a b)) rfl
theorem p37481 : (c1512 a b) * TCGen.eval a b TCGen.A = (c7828 a b) := tc_inv a b (p37480 a b)
theorem p37482 : (c4660 a b) * TCGen.eval a b TCGen.A = (c7829 a b) := rfl
theorem p37484 : (c7829 a b) * TCGen.eval a b TCGen.B = (c7122 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p796 a b)) (p798 a b)) (p13113 a b)) (p13139 a b)) (p16093 a b)) (p37482 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p16582 a b)) (p36473 a b)) (p11402 a b)) (p11400 a b)) (p13832 a b)) (p23124 a b)) (p29274 a b)) (p29272 a b)) rfl
theorem p37486 : (c4832 a b) * TCGen.eval a b TCGen.b = (c7830 a b) := rfl
theorem p37487 : (c7830 a b) * TCGen.eval a b TCGen.B = (c4832 a b) := tc_inv a b (p37486 a b)
theorem p37488 : (c7830 a b) * TCGen.eval a b TCGen.b = (c6265 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p796 a b)) (p16193 a b)) (p16195 a b)) (p16591 a b)) (p37486 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p793 a b)) (p9448 a b)) (p9642 a b)) (p25334 a b)) (p4325 a b)) (p37302 a b)) (p37312 a b)) (p16782 a b)) (p37314 a b)) rfl
theorem p37490 : (c3972 a b) * TCGen.eval a b TCGen.B = (c7831 a b) := rfl
theorem p37491 : (c7831 a b) * TCGen.eval a b TCGen.b = (c3972 a b) := tc_inv a b (p37490 a b)
theorem p37492 : (c7831 a b) * TCGen.eval a b TCGen.B = (c7832 a b) := rfl
theorem p37493 : (c7832 a b) * TCGen.eval a b TCGen.b = (c7831 a b) := tc_inv a b (p37492 a b)
theorem p37494 : (c7832 a b) * TCGen.eval a b TCGen.a = (c7833 a b) := rfl
theorem p37496 : (c7833 a b) * TCGen.eval a b TCGen.B = (c7763 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p794 a b)) (p16405 a b)) (p16196 a b)) (p16194 a b)) (p13589 a b)) (p13126 a b)) (p37490 a b)) (p37492 a b)) (p37494 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c301 a b)) (p16582 a b)) (p9641 a b)) (p9449 a b)) (p13279 a b)) (p13295 a b)) (p37212 a b)) rfl
theorem p37498 : (c4894 a b) * TCGen.eval a b TCGen.b = (c7834 a b) := rfl
theorem p37499 : (c7834 a b) * TCGen.eval a b TCGen.B = (c4894 a b) := tc_inv a b (p37498 a b)
theorem p37501 : (c4873 a b) * TCGen.eval a b TCGen.B = (c7835 a b) := rfl
theorem p37503 : (c7835 a b) * TCGen.eval a b TCGen.a = (c5317 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p13265 a b)) (p277 a b)) (p31088 a b)) (p31081 a b)) (p16697 a b)) (p37501 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p796 a b)) (p798 a b)) (p4977 a b)) (p13116 a b)) (p31162 a b)) rfl
theorem p37505 : (c7282 a b) * TCGen.eval a b TCGen.b = (c302 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b] [] [TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p13265 a b)) (p21369 a b)) (p1445 a b)) (p1447 a b)) (p1449 a b)) (p5625 a b)) (p5627 a b)) (p37061 a b)) (p19843 a b)) (p31644 a b)) (p31646 a b)) (path_nil a b (c302 a b)) rfl
theorem p37506 : (c7282 a b) = (c4703 a b) := tc_col_i a b (p37505 a b) (p16405 a b) rfl
theorem p37507 : (c4703 a b) = (c7282 a b) := tc_sym (p37506 a b)
theorem p37508 : (c7282 a b) = (c4703 a b) := tc_sym (p37507 a b)
theorem p37509 : (c4703 a b) = (c7282 a b) := tc_sym (p37508 a b)
theorem p37510 : (c4808 a b) = (c7283 a b) := tc_col a b (p37509 a b) (p16495 a b) (p31648 a b)
theorem p37511 : (c7283 a b) = (c4808 a b) := tc_sym (p37510 a b)
theorem p37512 : (c4703 a b) = (c7282 a b) := tc_sym (p37508 a b)
theorem p37513 : (c4702 a b) = (c7281 a b) := tc_col a b (p37512 a b) (p16196 a b) (p31647 a b)
theorem p37514 : (c7281 a b) = (c4702 a b) := tc_sym (p37513 a b)
theorem p37515 : (c4808 a b) = (c7283 a b) := tc_sym (p37511 a b)
theorem p37516 : (c4807 a b) = (c5950 a b) := tc_col a b (p37515 a b) (p16493 a b) (p31650 a b)
theorem p37517 : (c5950 a b) = (c4807 a b) := tc_sym (p37516 a b)
theorem p37518 : (c4702 a b) = (c7281 a b) := tc_sym (p37514 a b)
theorem p37519 : (c7816 a b) = (c5271 a b) := tc_col a b (p37518 a b) (p37408 a b) (p31645 a b)
theorem p37520 : (c5271 a b) = (c7816 a b) := tc_sym (p37519 a b)
theorem p37521 : (c7816 a b) = (c5271 a b) := tc_sym (p37520 a b)
theorem p37522 : (c4807 a b) = (c5950 a b) := tc_sym (p37517 a b)
theorem p37523 : (c7815 a b) = (c5949 a b) := tc_col a b (p37522 a b) (p37392 a b) (p23889 a b)
theorem p37524 : (c5949 a b) = (c7815 a b) := tc_sym (p37523 a b)
theorem p37525 : (c7815 a b) = (c5949 a b) := tc_sym (p37524 a b)
theorem p37526 : (c4807 a b) = (c5950 a b) := tc_sym (p37517 a b)
theorem p37527 : (c4806 a b) = (c5966 a b) := tc_col a b (p37526 a b) (p16491 a b) (p24173 a b)
theorem p37528 : (c5966 a b) = (c4806 a b) := tc_sym (p37527 a b)
theorem p37529 : (c5271 a b) = (c7816 a b) := tc_sym (p37521 a b)
theorem p37530 : (c5271 a b) * TCGen.eval a b TCGen.a = (c4702 a b) := tc_cong a b (p37529 a b) (p37409 a b) rfl
theorem p37531 : (c4702 a b) * TCGen.eval a b TCGen.A = (c5271 a b) := tc_inv a b (p37530 a b)
theorem p37532 : (c5949 a b) = (c7815 a b) := tc_sym (p37525 a b)
theorem p37533 : (c5949 a b) * TCGen.eval a b TCGen.A = (c4807 a b) := tc_cong a b (p37532 a b) (p37391 a b) rfl
theorem p37534 : (c4807 a b) * TCGen.eval a b TCGen.a = (c5949 a b) := tc_inv a b (p37533 a b)
theorem p37535 : (c5949 a b) = (c7815 a b) := tc_sym (p37525 a b)
theorem p37536 : (c6019 a b) = (c7814 a b) := tc_col a b (p37535 a b) (p24116 a b) (p37390 a b)
theorem p37537 : (c7814 a b) = (c6019 a b) := tc_sym (p37536 a b)
theorem p37538 : (c4806 a b) = (c5966 a b) := tc_sym (p37528 a b)
theorem p37539 : (c4806 a b) * TCGen.eval a b TCGen.A = (c5951 a b) := tc_cong a b (p37538 a b) (p23927 a b) rfl
theorem p37540 : (c5951 a b) * TCGen.eval a b TCGen.a = (c4806 a b) := tc_inv a b (p37539 a b)
theorem p37541 : (c4806 a b) = (c5966 a b) := tc_sym (p37528 a b)
theorem p37542 : (c4806 a b) * TCGen.eval a b TCGen.b = (c5967 a b) := tc_cong a b (p37541 a b) (p23928 a b) rfl
theorem p37543 : (c5967 a b) * TCGen.eval a b TCGen.B = (c4806 a b) := tc_inv a b (p37542 a b)
theorem p37544 : (c6019 a b) = (c7814 a b) := tc_sym (p37537 a b)
theorem p37545 : (c6019 a b) * TCGen.eval a b TCGen.A = (c7813 a b) := tc_cong a b (p37544 a b) (p37388 a b) rfl
theorem p37547 : (c4787 a b) * TCGen.eval a b TCGen.B = (c7836 a b) := rfl
theorem p37548 : (c7836 a b) * TCGen.eval a b TCGen.b = (c4787 a b) := tc_inv a b (p37547 a b)
theorem p37549 : (c7836 a b) * TCGen.eval a b TCGen.a = (c7837 a b) := rfl
theorem p37551 : (c7837 a b) * TCGen.eval a b TCGen.B = (c7838 a b) := rfl
theorem p37553 : (c7838 a b) * TCGen.eval a b TCGen.B = (c5271 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p13265 a b)) (p276 a b)) (p21348 a b)) (p1447 a b)) (p37463 a b)) (p37547 a b)) (p37549 a b)) (p37551 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p796 a b)) (p16193 a b)) (p37531 a b)) rfl
theorem p37554 : (c5271 a b) * TCGen.eval a b TCGen.b = (c7838 a b) := tc_inv a b (p37553 a b)
theorem p37555 : (c4919 a b) * TCGen.eval a b TCGen.a = (c7839 a b) := rfl
theorem p37556 : (c7839 a b) * TCGen.eval a b TCGen.A = (c4919 a b) := tc_inv a b (p37555 a b)
theorem p37557 : (c7839 a b) * TCGen.eval a b TCGen.a = (c7840 a b) := rfl
theorem p37558 : (c7840 a b) * TCGen.eval a b TCGen.A = (c7839 a b) := tc_inv a b (p37557 a b)
theorem p37559 : (c7840 a b) * TCGen.eval a b TCGen.b = (c7841 a b) := rfl
theorem p37560 : (c7841 a b) * TCGen.eval a b TCGen.B = (c7840 a b) := tc_inv a b (p37559 a b)
theorem p37561 : (c7841 a b) * TCGen.eval a b TCGen.a = (c4944 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p13265 a b)) (p277 a b)) (p9414 a b)) (p16582 a b)) (p36473 a b)) (p36422 a b)) (p4327 a b)) (p25336 a b)) (p16811 a b)) (p37555 a b)) (p37557 a b)) (p37559 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p16405 a b)) (p16495 a b)) (p16875 a b)) rfl
theorem p37562 : (c4944 a b) * TCGen.eval a b TCGen.A = (c7841 a b) := tc_inv a b (p37561 a b)
theorem p37563 : (c5031 a b) * TCGen.eval a b TCGen.b = (c7842 a b) := rfl
theorem p37565 : (c7842 a b) * TCGen.eval a b TCGen.b = (c7843 a b) := rfl
theorem p37567 : (c7843 a b) * TCGen.eval a b TCGen.a = (c7844 a b) := rfl
theorem p37569 : (c7844 a b) * TCGen.eval a b TCGen.a = (c7845 a b) := rfl
theorem p37570 : (c7845 a b) * TCGen.eval a b TCGen.A = (c7844 a b) := tc_inv a b (p37569 a b)
theorem p37571 : (c7845 a b) * TCGen.eval a b TCGen.b = (c5269 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p13265 a b)) (p277 a b)) (p279 a b)) (p31073 a b)) (p31066 a b)) (p17135 a b)) (p37563 a b)) (p37565 a b)) (p37567 a b)) (p37569 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p16405 a b)) (p16196 a b)) (p37531 a b)) (p19841 a b)) (p19839 a b)) rfl
theorem p37572 : (c5269 a b) * TCGen.eval a b TCGen.B = (c7845 a b) := tc_inv a b (p37571 a b)
theorem p37573 : (c5031 a b) * TCGen.eval a b TCGen.B = (c7846 a b) := rfl
theorem p37575 : (c7846 a b) * TCGen.eval a b TCGen.B = (c7847 a b) := rfl
theorem p37577 : (c7847 a b) * TCGen.eval a b TCGen.a = (c7848 a b) := rfl
theorem p37578 : (c7848 a b) * TCGen.eval a b TCGen.A = (c7847 a b) := tc_inv a b (p37577 a b)
theorem p37579 : (c7848 a b) * TCGen.eval a b TCGen.a = (c7849 a b) := rfl
theorem p37580 : (c7849 a b) * TCGen.eval a b TCGen.A = (c7848 a b) := tc_inv a b (p37579 a b)
theorem p37581 : (c7849 a b) * TCGen.eval a b TCGen.B = (c7850 a b) := rfl
theorem p37582 : (c7850 a b) * TCGen.eval a b TCGen.b = (c7849 a b) := tc_inv a b (p37581 a b)
theorem p37583 : (c7850 a b) * TCGen.eval a b TCGen.B = (c5270 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p13265 a b)) (p277 a b)) (p31088 a b)) (p6513 a b)) (p31066 a b)) (p17135 a b)) (p37573 a b)) (p37575 a b)) (p37577 a b)) (p37579 a b)) (p37581 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p796 a b)) (p16193 a b)) (p37531 a b)) (p19841 a b)) rfl
theorem p37584 : (c5270 a b) * TCGen.eval a b TCGen.b = (c7850 a b) := tc_inv a b (p37583 a b)
theorem p37585 : (c4874 a b) * TCGen.eval a b TCGen.b = (c7851 a b) := rfl
theorem p37586 : (c7851 a b) * TCGen.eval a b TCGen.B = (c4874 a b) := tc_inv a b (p37585 a b)
theorem p37587 : (c7851 a b) * TCGen.eval a b TCGen.A = (c7852 a b) := rfl
theorem p37588 : (c7852 a b) * TCGen.eval a b TCGen.a = (c7851 a b) := tc_inv a b (p37587 a b)
theorem p37589 : (c7852 a b) * TCGen.eval a b TCGen.b = (c7853 a b) := rfl
theorem p37590 : (c7853 a b) * TCGen.eval a b TCGen.B = (c7852 a b) := tc_inv a b (p37589 a b)
theorem p37591 : (c7853 a b) * TCGen.eval a b TCGen.a = (c7854 a b) := rfl
theorem p37593 : (c7854 a b) * TCGen.eval a b TCGen.b = (c7855 a b) := rfl
theorem p37594 : (c7855 a b) * TCGen.eval a b TCGen.B = (c7854 a b) := tc_inv a b (p37593 a b)
theorem p37595 : (c7855 a b) * TCGen.eval a b TCGen.A = (c7856 a b) := rfl
theorem p37596 : (c7856 a b) * TCGen.eval a b TCGen.a = (c7855 a b) := tc_inv a b (p37595 a b)
theorem p37597 : (c7856 a b) * TCGen.eval a b TCGen.b = (c4906 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p13265 a b)) (p21369 a b)) (p21365 a b)) (p16429 a b)) (p16699 a b)) (p37585 a b)) (p37587 a b)) (p37589 a b)) (p37591 a b)) (p37593 a b)) (p37595 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p16405 a b)) (p16591 a b)) (p16777 a b)) (p16779 a b)) rfl
theorem p37598 : (c4906 a b) * TCGen.eval a b TCGen.B = (c7856 a b) := tc_inv a b (p37597 a b)
theorem p37599 : (c4780 a b) * TCGen.eval a b TCGen.a = (c7857 a b) := rfl
theorem p37601 : (c7857 a b) * TCGen.eval a b TCGen.b = (c7858 a b) := rfl
theorem p37603 : (c7858 a b) * TCGen.eval a b TCGen.A = (c7859 a b) := rfl
theorem p37604 : (c7859 a b) * TCGen.eval a b TCGen.a = (c7858 a b) := tc_inv a b (p37603 a b)
theorem p37605 : (c7859 a b) * TCGen.eval a b TCGen.B = (c6669 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p13265 a b)) (p21369 a b)) (p21365 a b)) (p16425 a b)) (p37599 a b)) (p37601 a b)) (p37603 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p796 a b)) (p13589 a b)) (p13126 a b)) (p13124 a b)) (p30460 a b)) (p30464 a b)) (p14828 a b)) (p26948 a b)) rfl
theorem p37606 : (c6669 a b) * TCGen.eval a b TCGen.b = (c7859 a b) := tc_inv a b (p37605 a b)
theorem p37607 : (c513 a b) * TCGen.eval a b TCGen.B = (c7860 a b) := rfl
theorem p37608 : (c7860 a b) * TCGen.eval a b TCGen.b = (c513 a b) := tc_inv a b (p37607 a b)
theorem p37609 : (c7860 a b) * TCGen.eval a b TCGen.B = (c7861 a b) := rfl
theorem p37610 : (c7861 a b) * TCGen.eval a b TCGen.b = (c7860 a b) := tc_inv a b (p37609 a b)
theorem p37611 : (c7861 a b) * TCGen.eval a b TCGen.a = (c7862 a b) := rfl
theorem p37612 : (c7862 a b) * TCGen.eval a b TCGen.A = (c7861 a b) := tc_inv a b (p37611 a b)
theorem p37613 : (c7862 a b) * TCGen.eval a b TCGen.B = (c7863 a b) := rfl
theorem p37614 : (c7863 a b) * TCGen.eval a b TCGen.b = (c7862 a b) := tc_inv a b (p37613 a b)
theorem p37615 : (c7863 a b) * TCGen.eval a b TCGen.B = (c4807 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p13265 a b)) (p276 a b)) (p21348 a b)) (p1446 a b)) (p1444 a b)) (p1442 a b)) (p37607 a b)) (p37609 a b)) (p37611 a b)) (p37613 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c302 a b)) (p796 a b)) (p16193 a b)) (p16195 a b)) (p16495 a b)) (p16493 a b)) rfl
theorem p37616 : (c4807 a b) * TCGen.eval a b TCGen.b = (c7863 a b) := tc_inv a b (p37615 a b)
theorem p37620 : (c7823 a b) * TCGen.eval a b TCGen.B = (c7865 a b) := rfl
theorem p37623 : (c7821 a b) * TCGen.eval a b TCGen.b = (c7866 a b) := rfl
theorem p37626 : (c4003 a b) * TCGen.eval a b TCGen.B = (c7867 a b) := rfl
theorem p37627 : (c7867 a b) * TCGen.eval a b TCGen.b = (c4003 a b) := tc_inv a b (p37626 a b)
theorem p37628 : (c7867 a b) * TCGen.eval a b TCGen.a = (c7838 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p13126 a b)) (p13595 a b)) (p37626 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p16193 a b)) (p37531 a b)) (p37554 a b)) rfl
theorem p37629 : (c7838 a b) * TCGen.eval a b TCGen.A = (c7867 a b) := tc_inv a b (p37628 a b)
theorem p37630 : (c5970 a b) * TCGen.eval a b TCGen.a = (c5271 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p4975 a b)) (p4973 a b)) (p4895 a b)) (p13509 a b)) (p5222 a b)) (p5224 a b)) (p13903 a b)) (p32278 a b)) (path_step a b (path_step a b (path_nil a b (c303 a b)) (p16193 a b)) (p37531 a b)) rfl
theorem p37631 : (c5970 a b) = (c5270 a b) := tc_col_i a b (p37630 a b) (p19841 a b) rfl
theorem p37632 : (c5270 a b) = (c5970 a b) := tc_sym (p37631 a b)
theorem p37633 : (c5970 a b) = (c5270 a b) := tc_sym (p37632 a b)
theorem p37634 : (c5270 a b) = (c5970 a b) := tc_sym (p37633 a b)
theorem p37635 : (c5270 a b) * TCGen.eval a b TCGen.A = (c5969 a b) := tc_cong a b (p37634 a b) (p23935 a b) rfl
theorem p37637 : (c5270 a b) = (c5970 a b) := tc_sym (p37633 a b)
theorem p37638 : (c7850 a b) = (c4082 a b) := tc_col a b (p37637 a b) (p37584 a b) (p32279 a b)
theorem p37639 : (c4082 a b) = (c7850 a b) := tc_sym (p37638 a b)
theorem p37640 : (c7850 a b) = (c4082 a b) := tc_sym (p37639 a b)
theorem p37641 : (c4082 a b) = (c7850 a b) := tc_sym (p37640 a b)
theorem p37642 : (c4083 a b) = (c7849 a b) := tc_col a b (p37641 a b) (p13905 a b) (p37582 a b)
theorem p37643 : (c7849 a b) = (c4083 a b) := tc_sym (p37642 a b)
theorem p37644 : (c4082 a b) = (c7850 a b) := tc_sym (p37640 a b)
theorem p37645 : (c4082 a b) * TCGen.eval a b TCGen.B = (c5270 a b) := tc_cong a b (p37644 a b) (p37583 a b) rfl
theorem p37646 : (c5270 a b) * TCGen.eval a b TCGen.b = (c4082 a b) := tc_inv a b (p37645 a b)
theorem p37647 : (c4083 a b) = (c7849 a b) := tc_sym (p37643 a b)
theorem p37648 : (c4084 a b) = (c7848 a b) := tc_col a b (p37647 a b) (p13907 a b) (p37580 a b)
theorem p37649 : (c7848 a b) = (c4084 a b) := tc_sym (p37648 a b)
theorem p37650 : (c4084 a b) = (c7848 a b) := tc_sym (p37649 a b)
theorem p37651 : (c4084 a b) * TCGen.eval a b TCGen.A = (c7847 a b) := tc_cong a b (p37650 a b) (p37578 a b) rfl
theorem p37652 : (c7847 a b) * TCGen.eval a b TCGen.a = (c4084 a b) := tc_inv a b (p37651 a b)
theorem p37653 : (c7834 a b) * TCGen.eval a b TCGen.A = (c7868 a b) := rfl
theorem p37654 : (c7868 a b) * TCGen.eval a b TCGen.a = (c7834 a b) := tc_inv a b (p37653 a b)
theorem p37655 : (c7868 a b) * TCGen.eval a b TCGen.a = (c7831 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.b, TCGen.A] [TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p16751 a b)) (p16753 a b)) (p16754 a b)) (p37498 a b)) (p37653 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p13126 a b)) (p13124 a b)) (p13123 a b)) (p37490 a b)) rfl
theorem p37656 : (c7834 a b) = (c7831 a b) := tc_col a b rfl (p37654 a b) (p37655 a b)
theorem p37657 : (c7831 a b) = (c7834 a b) := tc_sym (p37656 a b)
theorem p37658 : (c7834 a b) = (c7831 a b) := tc_sym (p37657 a b)
theorem p37659 : (c7831 a b) = (c7834 a b) := tc_sym (p37658 a b)
theorem p37660 : (c7831 a b) * TCGen.eval a b TCGen.A = (c7868 a b) := tc_cong a b (p37659 a b) (p37653 a b) rfl
theorem p37662 : (c7831 a b) = (c7834 a b) := tc_sym (p37658 a b)
theorem p37663 : (c7832 a b) = (c4894 a b) := tc_col a b (p37662 a b) (p37492 a b) (p37499 a b)
theorem p37664 : (c4894 a b) = (c7832 a b) := tc_sym (p37663 a b)
theorem p37665 : (c7832 a b) = (c4894 a b) := tc_sym (p37664 a b)
theorem p37666 : (c4894 a b) = (c7832 a b) := tc_sym (p37665 a b)
theorem p37667 : (c4896 a b) = (c7833 a b) := tc_col a b (p37666 a b) (p16755 a b) (p37494 a b)
theorem p37668 : (c7833 a b) = (c4896 a b) := tc_sym (p37667 a b)
theorem p37669 : (c4894 a b) = (c7832 a b) := tc_sym (p37665 a b)
theorem p37670 : (c4894 a b) * TCGen.eval a b TCGen.b = (c7831 a b) := tc_cong a b (p37669 a b) (p37493 a b) rfl
theorem p37671 : (c7831 a b) * TCGen.eval a b TCGen.B = (c4894 a b) := tc_inv a b (p37670 a b)
theorem p37672 : (c4896 a b) = (c7833 a b) := tc_sym (p37668 a b)
theorem p37673 : (c7766 a b) = (c7763 a b) := tc_col a b (p37672 a b) (p37232 a b) (p37496 a b)
theorem p37674 : (c7763 a b) = (c7766 a b) := tc_sym (p37673 a b)
theorem p37675 : (c7766 a b) = (c7763 a b) := tc_sym (p37674 a b)
theorem p37676 : (c7763 a b) = (c7766 a b) := tc_sym (p37675 a b)
theorem p37677 : (c7764 a b) = (c7767 a b) := tc_col a b (p37676 a b) (p37214 a b) (p37234 a b)
theorem p37678 : (c7767 a b) = (c7764 a b) := tc_sym (p37677 a b)
theorem p37679 : (c7763 a b) = (c7766 a b) := tc_sym (p37675 a b)
theorem p37680 : (c7763 a b) * TCGen.eval a b TCGen.b = (c4896 a b) := tc_cong a b (p37679 a b) (p37233 a b) rfl
theorem p37681 : (c4896 a b) * TCGen.eval a b TCGen.B = (c7763 a b) := tc_inv a b (p37680 a b)
theorem p37682 : (c7764 a b) = (c7767 a b) := tc_sym (p37678 a b)
theorem p37683 : (c7765 a b) = (c7768 a b) := tc_col a b (p37682 a b) (p37216 a b) (p37236 a b)
theorem p37684 : (c7768 a b) = (c7765 a b) := tc_sym (p37683 a b)
theorem p37685 : (c7765 a b) = (c7768 a b) := tc_sym (p37684 a b)
theorem p37686 : (c7765 a b) * TCGen.eval a b TCGen.B = (c7769 a b) := tc_cong a b (p37685 a b) (p37238 a b) rfl
theorem p37687 : (c7769 a b) * TCGen.eval a b TCGen.b = (c7765 a b) := tc_inv a b (p37686 a b)
theorem p37688 : (c7831 a b) * TCGen.eval a b TCGen.a = (c7869 a b) := rfl
theorem p37689 : (c7869 a b) * TCGen.eval a b TCGen.A = (c7831 a b) := tc_inv a b (p37688 a b)
theorem p37690 : (c7869 a b) * TCGen.eval a b TCGen.b = (c7870 a b) := rfl
theorem p37692 : (c7870 a b) * TCGen.eval a b TCGen.b = (c7871 a b) := rfl
theorem p37693 : (c7871 a b) * TCGen.eval a b TCGen.B = (c7870 a b) := tc_inv a b (p37692 a b)
theorem p37694 : (c7871 a b) * TCGen.eval a b TCGen.a = (c7865 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p16751 a b)) (p37670 a b)) (p37688 a b)) (p37690 a b)) (p37692 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p797 a b)) (p16405 a b)) (p16495 a b)) (p37432 a b)) (p37620 a b)) rfl
theorem p37695 : (c7865 a b) * TCGen.eval a b TCGen.A = (c7871 a b) := tc_inv a b (p37694 a b)
theorem p37696 : (c7869 a b) * TCGen.eval a b TCGen.B = (c7872 a b) := rfl
theorem p37698 : (c7872 a b) * TCGen.eval a b TCGen.B = (c7873 a b) := rfl
theorem p37700 : (c7873 a b) * TCGen.eval a b TCGen.a = (c7863 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.b, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p13126 a b)) (p37490 a b)) (p37688 a b)) (p37696 a b)) (p37698 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p16193 a b)) (p16195 a b)) (p16495 a b)) (p16493 a b)) (p37616 a b)) rfl
theorem p37701 : (c7863 a b) * TCGen.eval a b TCGen.A = (c7873 a b) := tc_inv a b (p37700 a b)
theorem p37702 : (c4014 a b) * TCGen.eval a b TCGen.a = (c7874 a b) := rfl
theorem p37703 : (c7874 a b) * TCGen.eval a b TCGen.A = (c4014 a b) := tc_inv a b (p37702 a b)
theorem p37704 : (c7874 a b) * TCGen.eval a b TCGen.B = (c7875 a b) := rfl
theorem p37706 : (c7875 a b) * TCGen.eval a b TCGen.a = (c7876 a b) := rfl
theorem p37708 : (c7876 a b) * TCGen.eval a b TCGen.a = (c7877 a b) := rfl
theorem p37710 : (c7877 a b) * TCGen.eval a b TCGen.a = (c7878 a b) := rfl
theorem p37711 : (c7878 a b) * TCGen.eval a b TCGen.A = (c7877 a b) := tc_inv a b (p37710 a b)
theorem p37712 : (c7878 a b) * TCGen.eval a b TCGen.B = (c5969 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p4975 a b)) (p4976 a b)) (p13113 a b)) (p13139 a b)) (p13251 a b)) (p37702 a b)) (p37704 a b)) (p37706 a b)) (p37708 a b)) (p37710 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p16193 a b)) (p37531 a b)) (p19841 a b)) (p37635 a b)) rfl
theorem p37713 : (c5969 a b) * TCGen.eval a b TCGen.b = (c7878 a b) := tc_inv a b (p37712 a b)
theorem p37714 : (c5754 a b) * TCGen.eval a b TCGen.b = (c3971 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p4975 a b)) (p13116 a b)) (p31162 a b)) (p31161 a b)) (p16705 a b)) (p31139 a b)) (p31498 a b)) (p31497 a b)) (p23102 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p13126 a b)) (p13124 a b)) (p13122 a b)) (p13121 a b)) rfl
theorem p37715 : (c3971 a b) * TCGen.eval a b TCGen.B = (c5754 a b) := tc_inv a b (p37714 a b)
theorem p37716 : (c1677 a b) * TCGen.eval a b TCGen.a = (c7879 a b) := rfl
theorem p37717 : (c7879 a b) * TCGen.eval a b TCGen.A = (c1677 a b) := tc_inv a b (p37716 a b)
theorem p37718 : (c7879 a b) * TCGen.eval a b TCGen.b = (c7880 a b) := rfl
theorem p37720 : (c7880 a b) * TCGen.eval a b TCGen.b = (c7881 a b) := rfl
theorem p37722 : (c7881 a b) * TCGen.eval a b TCGen.a = (c7882 a b) := rfl
theorem p37724 : (c7882 a b) * TCGen.eval a b TCGen.a = (c7883 a b) := rfl
theorem p37726 : (c7883 a b) * TCGen.eval a b TCGen.b = (c4943 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p4975 a b)) (p13116 a b)) (p5253 a b)) (p5196 a b)) (p37716 a b)) (p37718 a b)) (p37720 a b)) (p37722 a b)) (p37724 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p797 a b)) (p16405 a b)) (p16495 a b)) (p16875 a b)) (p16873 a b)) rfl
theorem p37727 : (c4943 a b) * TCGen.eval a b TCGen.B = (c7883 a b) := tc_inv a b (p37726 a b)
theorem p37728 : (c4070 a b) * TCGen.eval a b TCGen.B = (c4895 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p4975 a b)) (p4973 a b)) (p4894 a b)) (p4893 a b)) (p4895 a b)) (p13521 a b)) (p13517 a b)) (p13518 a b)) (p13875 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p16751 a b)) (p16753 a b)) (p37329 a b)) (p37330 a b)) rfl
theorem p37729 : (c4895 a b) * TCGen.eval a b TCGen.b = (c4070 a b) := tc_inv a b (p37728 a b)
theorem p37730 : (c7879 a b) * TCGen.eval a b TCGen.B = (c7884 a b) := rfl
theorem p37732 : (c7884 a b) * TCGen.eval a b TCGen.B = (c7885 a b) := rfl
theorem p37734 : (c7885 a b) * TCGen.eval a b TCGen.a = (c7886 a b) := rfl
theorem p37736 : (c7886 a b) * TCGen.eval a b TCGen.a = (c7887 a b) := rfl
theorem p37738 : (c7887 a b) * TCGen.eval a b TCGen.B = (c7888 a b) := rfl
theorem p37740 : (c7888 a b) * TCGen.eval a b TCGen.B = (c4944 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p4975 a b)) (p4973 a b)) (p5194 a b)) (p5196 a b)) (p37716 a b)) (p37730 a b)) (p37732 a b)) (p37734 a b)) (p37736 a b)) (p37738 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p16193 a b)) (p16195 a b)) (p16495 a b)) (p16875 a b)) rfl
theorem p37741 : (c4944 a b) * TCGen.eval a b TCGen.b = (c7888 a b) := tc_inv a b (p37740 a b)
theorem p37742 : (c7764 a b) * TCGen.eval a b TCGen.b = (c7889 a b) := rfl
theorem p37743 : (c7889 a b) * TCGen.eval a b TCGen.B = (c7764 a b) := tc_inv a b (p37742 a b)
theorem p37744 : (c7889 a b) * TCGen.eval a b TCGen.a = (c7890 a b) := rfl
theorem p37745 : (c7890 a b) * TCGen.eval a b TCGen.A = (c7889 a b) := tc_inv a b (p37744 a b)
theorem p37746 : (c7890 a b) * TCGen.eval a b TCGen.B = (c7891 a b) := rfl
theorem p37747 : (c7891 a b) * TCGen.eval a b TCGen.b = (c7890 a b) := tc_inv a b (p37746 a b)
theorem p37748 : (c7891 a b) * TCGen.eval a b TCGen.a = (c7892 a b) := rfl
theorem p37749 : (c7892 a b) * TCGen.eval a b TCGen.A = (c7891 a b) := tc_inv a b (p37748 a b)
theorem p37750 : (c7892 a b) * TCGen.eval a b TCGen.b = (c7893 a b) := rfl
theorem p37751 : (c7893 a b) * TCGen.eval a b TCGen.B = (c7892 a b) := tc_inv a b (p37750 a b)
theorem p37752 : (c7893 a b) * TCGen.eval a b TCGen.a = (c703 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p16751 a b)) (p16755 a b)) (p37681 a b)) (p37214 a b)) (p37742 a b)) (p37744 a b)) (p37746 a b)) (p37748 a b)) (p37750 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p16193 a b)) (p37531 a b)) (p19842 a b)) (p30294 a b)) (p2097 a b)) rfl
theorem p37753 : (c703 a b) * TCGen.eval a b TCGen.A = (c7893 a b) := tc_inv a b (p37752 a b)
theorem p37754 : (c4071 a b) * TCGen.eval a b TCGen.b = (c7894 a b) := rfl
theorem p37756 : (c7894 a b) * TCGen.eval a b TCGen.A = (c7895 a b) := rfl
theorem p37758 : (c7895 a b) * TCGen.eval a b TCGen.b = (c4745 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p16751 a b)) (p16753 a b)) (p37729 a b)) (p13877 a b)) (p37754 a b)) (p37756 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p797 a b)) (p13265 a b)) (p276 a b)) (p13687 a b)) (p2310 a b)) (p16234 a b)) (p16309 a b)) (p16311 a b)) rfl
theorem p37760 : (c7755 a b) * TCGen.eval a b TCGen.b = (c7896 a b) := rfl
theorem p37762 : (c7896 a b) * TCGen.eval a b TCGen.A = (c7897 a b) := rfl
theorem p37764 : (c7897 a b) * TCGen.eval a b TCGen.B = (c7898 a b) := rfl
theorem p37766 : (c7898 a b) * TCGen.eval a b TCGen.a = (c7899 a b) := rfl
theorem p37768 : (c7899 a b) * TCGen.eval a b TCGen.b = (c7900 a b) := rfl
theorem p37770 : (c7900 a b) * TCGen.eval a b TCGen.A = (c7901 a b) := rfl
theorem p37772 : (c7901 a b) * TCGen.eval a b TCGen.B = (c7902 a b) := rfl
theorem p37773 : (c7902 a b) * TCGen.eval a b TCGen.b = (c7901 a b) := tc_inv a b (p37772 a b)
theorem p37774 : (c7902 a b) * TCGen.eval a b TCGen.a = (c7817 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B] [TCGen.b, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p16751 a b)) (p16753 a b)) (p37332 a b)) (p37151 a b)) (p37760 a b)) (p37762 a b)) (p37764 a b)) (p37766 a b)) (p37768 a b)) (p37770 a b)) (p37772 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p16193 a b)) (p16759 a b)) (p37413 a b)) rfl
theorem p37775 : (c7817 a b) * TCGen.eval a b TCGen.A = (c7902 a b) := tc_inv a b (p37774 a b)
theorem p37776 : (c7824 a b) * TCGen.eval a b TCGen.b = (c7903 a b) := rfl
theorem p37778 : (c7903 a b) * TCGen.eval a b TCGen.b = (c7904 a b) := rfl
theorem p37780 : (c7904 a b) * TCGen.eval a b TCGen.a = (c7905 a b) := rfl
theorem p37781 : (c7905 a b) * TCGen.eval a b TCGen.A = (c7904 a b) := tc_inv a b (p37780 a b)
theorem p37782 : (c7905 a b) * TCGen.eval a b TCGen.b = (c1821 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p13589 a b)) (p16751 a b)) (p37670 a b)) (p37491 a b)) (p13595 a b)) (p37470 a b)) (p37776 a b)) (p37778 a b)) (p37780 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c303 a b)) (p797 a b)) (p16405 a b)) (p16196 a b)) (p37531 a b)) (p19842 a b)) (p37062 a b)) rfl
theorem p37783 : (c1821 a b) * TCGen.eval a b TCGen.B = (c7905 a b) := tc_inv a b (p37782 a b)
theorem p37784 : (c7838 a b) * TCGen.eval a b TCGen.a = (c7906 a b) := rfl
theorem p37785 : (c7906 a b) * TCGen.eval a b TCGen.A = (c7838 a b) := tc_inv a b (p37784 a b)
theorem p37787 : (c7867 a b) * TCGen.eval a b TCGen.B = (c7907 a b) := rfl
theorem p37788 : (c7907 a b) * TCGen.eval a b TCGen.b = (c7867 a b) := tc_inv a b (p37787 a b)
theorem p37790 : (c4980 a b) * TCGen.eval a b TCGen.b = (c7908 a b) := rfl
theorem p37791 : (c7908 a b) * TCGen.eval a b TCGen.B = (c4980 a b) := tc_inv a b (p37790 a b)
theorem p37792 : (c7908 a b) * TCGen.eval a b TCGen.a = (c7909 a b) := rfl
theorem p37793 : (c7909 a b) * TCGen.eval a b TCGen.A = (c7908 a b) := tc_inv a b (p37792 a b)
theorem p37794 : (c7909 a b) * TCGen.eval a b TCGen.a = (c2528 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p799 a b)) (p13589 a b)) (p16751 a b)) (p16755 a b)) (p17013 a b)) (p37790 a b)) (p37792 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p13113 a b)) (p17751 a b)) (p12367 a b)) (p13963 a b)) rfl
theorem p37795 : (c2528 a b) * TCGen.eval a b TCGen.A = (c7909 a b) := tc_inv a b (p37794 a b)
theorem p37796 : (c7874 a b) * TCGen.eval a b TCGen.a = (c1704 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p799 a b)) (p13589 a b)) (p4975 a b)) (p13116 a b)) (p16705 a b)) (p16707 a b)) (p31121 a b)) (p23086 a b)) (p23088 a b)) (p22770 a b)) (p23067 a b)) (p16104 a b)) (p13251 a b)) (p37702 a b)) (path_step a b (path_nil a b (c304 a b)) (p13113 a b)) rfl
theorem p37797 : (c7874 a b) = (c3737 a b) := tc_col_i a b (p37796 a b) (p17751 a b) rfl
theorem p37798 : (c3737 a b) = (c7874 a b) := tc_sym (p37797 a b)
theorem p37799 : (c7874 a b) = (c3737 a b) := tc_sym (p37798 a b)
theorem p37800 : (c3737 a b) = (c7874 a b) := tc_sym (p37799 a b)
theorem p37801 : (c3736 a b) = (c4014 a b) := tc_col a b (p37800 a b) (p12367 a b) (p37703 a b)
theorem p37802 : (c4014 a b) = (c3736 a b) := tc_sym (p37801 a b)
theorem p37803 : (c3737 a b) = (c7874 a b) := tc_sym (p37799 a b)
theorem p37804 : (c3974 a b) = (c7875 a b) := tc_col a b (p37803 a b) (p17756 a b) (p37704 a b)
theorem p37805 : (c7875 a b) = (c3974 a b) := tc_sym (p37804 a b)
theorem p37806 : (c3736 a b) = (c4014 a b) := tc_sym (p37802 a b)
theorem p37807 : (c3788 a b) = (c3977 a b) := tc_col a b (p37806 a b) (p12502 a b) (p13252 a b)
theorem p37808 : (c3977 a b) = (c3788 a b) := tc_sym (p37807 a b)
theorem p37809 : (c3736 a b) = (c4014 a b) := tc_sym (p37802 a b)
theorem p37810 : (c3656 a b) = (c3813 a b) := tc_col a b (p37809 a b) (p12365 a b) (p17695 a b)
theorem p37811 : (c3813 a b) = (c3656 a b) := tc_sym (p37810 a b)
theorem p37815 : (c3974 a b) = (c7875 a b) := tc_sym (p37805 a b)
theorem p37816 : (c3974 a b) * TCGen.eval a b TCGen.a = (c7876 a b) := tc_cong a b (p37815 a b) (p37706 a b) rfl
theorem p37817 : (c7876 a b) * TCGen.eval a b TCGen.A = (c3974 a b) := tc_inv a b (p37816 a b)
theorem p37818 : (c3788 a b) = (c3977 a b) := tc_sym (p37808 a b)
theorem p37819 : (c3788 a b) * TCGen.eval a b TCGen.A = (c1704 a b) := tc_cong a b (p37818 a b) (p13140 a b) rfl
theorem p37820 : (c1704 a b) * TCGen.eval a b TCGen.a = (c3788 a b) := tc_inv a b (p37819 a b)
theorem p37821 : (c3788 a b) = (c3977 a b) := tc_sym (p37808 a b)
theorem p37822 : (c3787 a b) = (c4660 a b) := tc_col a b (p37821 a b) (p12500 a b) (p16093 a b)
theorem p37823 : (c4660 a b) = (c3787 a b) := tc_sym (p37822 a b)
theorem p37824 : (c3788 a b) = (c3977 a b) := tc_sym (p37808 a b)
theorem p37825 : (c3788 a b) * TCGen.eval a b TCGen.B = (c4664 a b) := tc_cong a b (p37824 a b) (p16103 a b) rfl
theorem p37826 : (c4664 a b) * TCGen.eval a b TCGen.b = (c3788 a b) := tc_inv a b (p37825 a b)
theorem p37827 : (c3656 a b) = (c3813 a b) := tc_sym (p37811 a b)
theorem p37828 : (c3655 a b) = (c3753 a b) := tc_col a b (p37827 a b) (p12151 a b) (p12605 a b)
theorem p37829 : (c3753 a b) = (c3655 a b) := tc_sym (p37828 a b)
theorem p37830 : (c3656 a b) = (c3813 a b) := tc_sym (p37811 a b)
theorem p37831 : (c2527 a b) = (c3814 a b) := tc_col a b (p37830 a b) (p12333 a b) (p12606 a b)
theorem p37832 : (c3814 a b) = (c2527 a b) := tc_sym (p37831 a b)
theorem p37833 : (c3787 a b) = (c4660 a b) := tc_sym (p37823 a b)
theorem p37834 : (c3786 a b) = (c7829 a b) := tc_col a b (p37833 a b) (p12498 a b) (p37482 a b)
theorem p37835 : (c7829 a b) = (c3786 a b) := tc_sym (p37834 a b)
theorem p37836 : (c3787 a b) = (c4660 a b) := tc_sym (p37823 a b)
theorem p37837 : (c3787 a b) * TCGen.eval a b TCGen.b = (c4661 a b) := tc_cong a b (p37836 a b) (p16095 a b) rfl
theorem p37838 : (c4661 a b) * TCGen.eval a b TCGen.B = (c3787 a b) := tc_inv a b (p37837 a b)
theorem p37839 : (c3655 a b) = (c3753 a b) := tc_sym (p37829 a b)
theorem p37840 : (c3654 a b) = (c770 a b) := tc_col a b (p37839 a b) (p12149 a b) (p34099 a b)
theorem p37841 : (c770 a b) = (c3654 a b) := tc_sym (p37840 a b)
theorem p37842 : (c3654 a b) = (c770 a b) := tc_sym (p37841 a b)
theorem p37843 : (c3655 a b) = (c3753 a b) := tc_sym (p37829 a b)
theorem p37844 : (c3760 a b) = (c7398 a b) := tc_col a b (p37843 a b) (p12426 a b) (p32679 a b)
theorem p37845 : (c7398 a b) = (c3760 a b) := tc_sym (p37844 a b)
theorem p37846 : (c2527 a b) = (c3814 a b) := tc_sym (p37832 a b)
theorem p37847 : (c3730 a b) = (c3815 a b) := tc_col a b (p37846 a b) (p12350 a b) (p12608 a b)
theorem p37848 : (c3815 a b) = (c3730 a b) := tc_sym (p37847 a b)
theorem p37849 : (c3786 a b) = (c7829 a b) := tc_sym (p37835 a b)
theorem p37850 : (c3785 a b) = (c7122 a b) := tc_col a b (p37849 a b) (p12496 a b) (p37484 a b)
theorem p37851 : (c7122 a b) = (c3785 a b) := tc_sym (p37850 a b)
theorem p37852 : (c770 a b) = (c3654 a b) := tc_sym (p37842 a b)
theorem p37853 : (c770 a b) * TCGen.eval a b TCGen.a = (c3655 a b) := tc_cong a b (p37852 a b) (p12148 a b) rfl
theorem p37854 : (c3655 a b) * TCGen.eval a b TCGen.A = (c770 a b) := tc_inv a b (p37853 a b)
theorem p37855 : (c770 a b) = (c3654 a b) := tc_sym (p37842 a b)
theorem p37856 : (c771 a b) = (c3653 a b) := tc_col a b (p37855 a b) (p2275 a b) (p12147 a b)
theorem p37857 : (c3653 a b) = (c771 a b) := tc_sym (p37856 a b)
theorem p37858 : (c770 a b) = (c3654 a b) := tc_sym (p37842 a b)
theorem p37859 : (c769 a b) = (c4153 a b) := tc_col a b (p37858 a b) (p2274 a b) (p34089 a b)
theorem p37860 : (c4153 a b) = (c769 a b) := tc_sym (p37859 a b)
theorem p37861 : (c3760 a b) = (c7398 a b) := tc_sym (p37845 a b)
theorem p37862 : (c3760 a b) * TCGen.eval a b TCGen.a = (c7399 a b) := tc_cong a b (p37861 a b) (p32681 a b) rfl
theorem p37863 : (c7399 a b) * TCGen.eval a b TCGen.A = (c3760 a b) := tc_inv a b (p37862 a b)
theorem p37864 : (c3730 a b) = (c3815 a b) := tc_sym (p37848 a b)
theorem p37865 : (c3730 a b) * TCGen.eval a b TCGen.a = (c3722 a b) := tc_cong a b (p37864 a b) (p13633 a b) rfl
theorem p37866 : (c3722 a b) * TCGen.eval a b TCGen.A = (c3730 a b) := tc_inv a b (p37865 a b)
theorem p37867 : (c3785 a b) = (c7122 a b) := tc_sym (p37851 a b)
theorem p37868 : (c3785 a b) * TCGen.eval a b TCGen.a = (c7123 a b) := tc_cong a b (p37867 a b) (p29271 a b) rfl
theorem p37869 : (c7123 a b) * TCGen.eval a b TCGen.A = (c3785 a b) := tc_inv a b (p37868 a b)
theorem p37870 : (c3785 a b) = (c7122 a b) := tc_sym (p37851 a b)
theorem p37871 : (c3785 a b) * TCGen.eval a b TCGen.B = (c2532 a b) := tc_cong a b (p37870 a b) (p29270 a b) rfl
theorem p37872 : (c2532 a b) * TCGen.eval a b TCGen.b = (c3785 a b) := tc_inv a b (p37871 a b)
theorem p37873 : (c771 a b) = (c3653 a b) := tc_sym (p37857 a b)
theorem p37874 : (c7404 a b) = (c3652 a b) := tc_col a b (p37873 a b) (p34077 a b) (p12145 a b)
theorem p37875 : (c3652 a b) = (c7404 a b) := tc_sym (p37874 a b)
theorem p37876 : (c7404 a b) = (c3652 a b) := tc_sym (p37875 a b)
theorem p37880 : (c769 a b) = (c4153 a b) := tc_sym (p37860 a b)
theorem p37881 : (c3724 a b) = (c802 a b) := tc_col a b (p37880 a b) (p34104 a b) (p14222 a b)
theorem p37882 : (c802 a b) = (c3724 a b) := tc_sym (p37881 a b)
theorem p37883 : (c3724 a b) = (c802 a b) := tc_sym (p37882 a b)
theorem p37884 : (c3652 a b) = (c7404 a b) := tc_sym (p37876 a b)
theorem p37885 : (c3652 a b) * TCGen.eval a b TCGen.a = (c771 a b) := tc_cong a b (p37884 a b) (p34078 a b) rfl
theorem p37886 : (c771 a b) * TCGen.eval a b TCGen.A = (c3652 a b) := tc_inv a b (p37885 a b)
theorem p37887 : (c802 a b) = (c3724 a b) := tc_sym (p37883 a b)
theorem p37888 : (c802 a b) * TCGen.eval a b TCGen.A = (c769 a b) := tc_cong a b (p37887 a b) (p34105 a b) rfl
theorem p37889 : (c769 a b) * TCGen.eval a b TCGen.a = (c802 a b) := tc_inv a b (p37888 a b)
theorem p37890 : (c802 a b) = (c3724 a b) := tc_sym (p37883 a b)
theorem p37891 : (c5482 a b) = (c3725 a b) := tc_col a b (p37890 a b) (p21299 a b) (p12338 a b)
theorem p37892 : (c3725 a b) = (c5482 a b) := tc_sym (p37891 a b)
theorem p37893 : (c5482 a b) = (c3725 a b) := tc_sym (p37892 a b)
theorem p37894 : (c3725 a b) = (c5482 a b) := tc_sym (p37893 a b)
theorem p37895 : (c3725 a b) * TCGen.eval a b TCGen.b = (c5481 a b) := tc_cong a b (p37894 a b) (p21297 a b) rfl
theorem p37896 : (c5481 a b) * TCGen.eval a b TCGen.B = (c3725 a b) := tc_inv a b (p37895 a b)
theorem p37897 : (c3725 a b) = (c5482 a b) := tc_sym (p37893 a b)
theorem p37898 : (c3725 a b) * TCGen.eval a b TCGen.B = (c802 a b) := tc_cong a b (p37897 a b) (p21298 a b) rfl
theorem p37899 : (c802 a b) * TCGen.eval a b TCGen.b = (c3725 a b) := tc_inv a b (p37898 a b)
theorem p37900 : (c7869 a b) * TCGen.eval a b TCGen.a = (c7910 a b) := rfl
theorem p37901 : (c7910 a b) * TCGen.eval a b TCGen.A = (c7869 a b) := tc_inv a b (p37900 a b)
theorem p37902 : (c7910 a b) * TCGen.eval a b TCGen.b = (c7911 a b) := rfl
theorem p37904 : (c7911 a b) * TCGen.eval a b TCGen.b = (c4206 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p799 a b)) (p13589 a b)) (p16751 a b)) (p37670 a b)) (p37688 a b)) (p37900 a b)) (p37902 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p13113 a b)) (p5260 a b)) (p5582 a b)) (p14104 a b)) (p2282 a b)) (p14315 a b)) (p14206 a b)) (p14405 a b)) rfl
theorem p37905 : (c4206 a b) * TCGen.eval a b TCGen.B = (c7911 a b) := tc_inv a b (p37904 a b)
theorem p37906 : (c7867 a b) * TCGen.eval a b TCGen.A = (c7912 a b) := rfl
theorem p37907 : (c7912 a b) * TCGen.eval a b TCGen.a = (c7867 a b) := tc_inv a b (p37906 a b)
theorem p37909 : (c7910 a b) * TCGen.eval a b TCGen.B = (c5380 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p799 a b)) (p13589 a b)) (p13126 a b)) (p37490 a b)) (p37688 a b)) (p37900 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p800 a b)) (p4887 a b)) (p5582 a b)) (p14104 a b)) (p1976 a b)) (p2304 a b)) (p14206 a b)) (p14405 a b)) (p20664 a b)) rfl
theorem p37910 : (c5380 a b) * TCGen.eval a b TCGen.b = (c7910 a b) := tc_inv a b (p37909 a b)
theorem p37911 : (c7817 a b) * TCGen.eval a b TCGen.a = (c7913 a b) := rfl
theorem p37913 : (c7913 a b) * TCGen.eval a b TCGen.b = (c7914 a b) := rfl
theorem p37914 : (c7914 a b) * TCGen.eval a b TCGen.B = (c7913 a b) := tc_inv a b (p37913 a b)
theorem p37915 : (c7914 a b) * TCGen.eval a b TCGen.a = (c7915 a b) := rfl
theorem p37916 : (c7915 a b) * TCGen.eval a b TCGen.A = (c7914 a b) := tc_inv a b (p37915 a b)
theorem p37917 : (c7915 a b) * TCGen.eval a b TCGen.B = (c7916 a b) := rfl
theorem p37918 : (c7916 a b) * TCGen.eval a b TCGen.b = (c7915 a b) := tc_inv a b (p37917 a b)
theorem p37919 : (c7916 a b) * TCGen.eval a b TCGen.a = (c5223 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p799 a b)) (p16193 a b)) (p16759 a b)) (p37413 a b)) (p37911 a b)) (p37913 a b)) (p37915 a b)) (p37917 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p800 a b)) (p4884 a b)) (p5064 a b)) (p5062 a b)) (p6187 a b)) (p26906 a b)) (p26912 a b)) rfl
theorem p37920 : (c5223 a b) * TCGen.eval a b TCGen.A = (c7916 a b) := tc_inv a b (p37919 a b)
theorem p37921 : (c7906 a b) * TCGen.eval a b TCGen.b = (c7917 a b) := rfl
theorem p37922 : (c7917 a b) * TCGen.eval a b TCGen.B = (c7906 a b) := tc_inv a b (p37921 a b)
theorem p37923 : (c7917 a b) * TCGen.eval a b TCGen.A = (c7918 a b) := rfl
theorem p37924 : (c7918 a b) * TCGen.eval a b TCGen.a = (c7917 a b) := tc_inv a b (p37923 a b)
theorem p37925 : (c7918 a b) * TCGen.eval a b TCGen.b = (c7919 a b) := rfl
theorem p37926 : (c7919 a b) * TCGen.eval a b TCGen.B = (c7918 a b) := tc_inv a b (p37925 a b)
theorem p37927 : (c7919 a b) * TCGen.eval a b TCGen.a = (c3774 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p799 a b)) (p16193 a b)) (p37531 a b)) (p37554 a b)) (p37784 a b)) (p37921 a b)) (p37923 a b)) (p37925 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p13113 a b)) (p37820 a b)) (p37825 a b)) (p23066 a b)) (p6491 a b)) (p22556 a b)) (p12460 a b)) rfl
theorem p37928 : (c3774 a b) * TCGen.eval a b TCGen.A = (c7919 a b) := tc_inv a b (p37927 a b)
theorem p37929 : (c5764 a b) * TCGen.eval a b TCGen.A = (c1648 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b, TCGen.A, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.a, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.A, TCGen.B] TCGen.A (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p799 a b)) (p16193 a b)) (p37531 a b)) (p19842 a b)) (p9901 a b)) (p10139 a b)) (p19053 a b)) (p11556 a b)) (p23124 a b)) (p23126 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c304 a b)) (p800 a b)) (p212 a b)) (p4918 a b)) (p4905 a b)) (p5121 a b)) rfl
theorem p37930 : (c5764 a b) = (c7157 a b) := tc_col_i a b (p37929 a b) (p30407 a b) rfl
theorem p37931 : (c7157 a b) = (c5764 a b) := tc_sym (p37930 a b)
theorem p37932 : (c5764 a b) = (c7157 a b) := tc_sym (p37931 a b)
theorem p37933 : (c5765 a b) = (c7160 a b) := tc_col a b (p37932 a b) (p23128 a b) (p30416 a b)
theorem p37934 : (c7160 a b) = (c5765 a b) := tc_sym (p37933 a b)
theorem p37935 : (c5764 a b) = (c7157 a b) := tc_sym (p37931 a b)
theorem p37936 : (c5764 a b) * TCGen.eval a b TCGen.A = (c1648 a b) := tc_cong a b (p37935 a b) (p30408 a b) rfl
theorem p37937 : (c1648 a b) * TCGen.eval a b TCGen.a = (c5764 a b) := tc_inv a b (p37936 a b)
theorem p37938 : (c5765 a b) = (c7160 a b) := tc_sym (p37934 a b)
theorem p37939 : (c5765 a b) * TCGen.eval a b TCGen.a = (c7161 a b) := tc_cong a b (p37938 a b) (p30418 a b) rfl
theorem p37940 : (c7161 a b) * TCGen.eval a b TCGen.A = (c5765 a b) := tc_inv a b (p37939 a b)
theorem p37941 : (c3657 a b) * TCGen.eval a b TCGen.b = (c7920 a b) := rfl
theorem p37942 : (c7920 a b) * TCGen.eval a b TCGen.B = (c3657 a b) := tc_inv a b (p37941 a b)
theorem p37943 : (c7920 a b) * TCGen.eval a b TCGen.a = (c7921 a b) := rfl
theorem p37945 : (c7921 a b) * TCGen.eval a b TCGen.a = (c1454 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c305 a b)) (p804 a b)) (p8823 a b)) (p29813 a b)) (p29803 a b)) (p29964 a b)) (p37941 a b)) (p37943 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c305 a b)) (p1017 a b)) (p28756 a b)) (p4348 a b)) (p4350 a b)) rfl
theorem p37946 : (c1454 a b) * TCGen.eval a b TCGen.A = (c7921 a b) := tc_inv a b (p37945 a b)
theorem p37947 : (c4650 a b) * TCGen.eval a b TCGen.a = (c7922 a b) := rfl
theorem p37948 : (c7922 a b) * TCGen.eval a b TCGen.A = (c4650 a b) := tc_inv a b (p37947 a b)
theorem p37949 : (c7922 a b) * TCGen.eval a b TCGen.b = (c7923 a b) := rfl
theorem p37950 : (c7923 a b) * TCGen.eval a b TCGen.B = (c7922 a b) := tc_inv a b (p37949 a b)
theorem p37951 : (c7923 a b) * TCGen.eval a b TCGen.a = (c2530 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.a, TCGen.b] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c305 a b)) (p804 a b)) (p8823 a b)) (p29787 a b)) (p971 a b)) (p36915 a b)) (p16065 a b)) (p37947 a b)) (p37949 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c305 a b)) (p1017 a b)) (p28756 a b)) (p4348 a b)) (p36528 a b)) (p7664 a b)) (p37009 a b)) (p8317 a b)) rfl
theorem p37952 : (c2530 a b) * TCGen.eval a b TCGen.A = (c7923 a b) := tc_inv a b (p37951 a b)
theorem p37953 : (c6877 a b) * TCGen.eval a b TCGen.a = (c2823 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c305 a b)) (p804 a b)) (p8823 a b)) (p29813 a b)) (p29806 a b)) (p29807 a b)) (p29803 a b)) (p27614 a b)) (p31783 a b)) (p31784 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c305 a b)) (p804 a b)) (p9019 a b)) (p9021 a b)) (p29854 a b)) (p29855 a b)) (p9299 a b)) rfl
theorem p37955 : (c7633 a b) * TCGen.eval a b TCGen.a = (c1804 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c305 a b)) (p804 a b)) (p806 a b)) (p9770 a b)) (p20706 a b)) (p29584 a b)) (p35430 a b)) (p15032 a b)) (p35483 a b)) (p33599 a b)) (p33601 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c305 a b)) (p8724 a b)) (p134 a b)) (p8732 a b)) (p8865 a b)) (p34645 a b)) rfl
theorem p37956 : (c7633 a b) = (c5358 a b) := tc_col_i a b (p37955 a b) (p20589 a b) rfl
theorem p37957 : (c5358 a b) = (c7633 a b) := tc_sym (p37956 a b)
theorem p37958 : (c7633 a b) = (c5358 a b) := tc_sym (p37957 a b)
theorem p37959 : (c5358 a b) = (c7633 a b) := tc_sym (p37958 a b)
theorem p37960 : (c7567 a b) = (c7634 a b) := tc_col a b (p37959 a b) (p34695 a b) (p33603 a b)
theorem p37961 : (c7634 a b) = (c7567 a b) := tc_sym (p37960 a b)
theorem p37962 : (c5358 a b) = (c7633 a b) := tc_sym (p37958 a b)
theorem p37963 : (c5358 a b) * TCGen.eval a b TCGen.B = (c7632 a b) := tc_cong a b (p37962 a b) (p33602 a b) rfl
theorem p37965 : (c7567 a b) = (c7634 a b) := tc_sym (p37961 a b)
theorem p37966 : (c7567 a b) * TCGen.eval a b TCGen.B = (c7635 a b) := tc_cong a b (p37965 a b) (p33605 a b) rfl
theorem p37967 : (c7635 a b) * TCGen.eval a b TCGen.b = (c7567 a b) := tc_inv a b (p37966 a b)
theorem p37968 : (c3786 a b) * TCGen.eval a b TCGen.b = (c2531 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c305 a b)) (p804 a b)) (p806 a b)) (p19565 a b)) (p19310 a b)) (p3735 a b)) (p19229 a b)) (p1973 a b)) (p5261 a b)) (p37820 a b)) (p12500 a b)) (p12498 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c305 a b)) (p1017 a b)) (p7662 a b)) (p7664 a b)) (p37009 a b)) rfl
theorem p37969 : (c2531 a b) * TCGen.eval a b TCGen.B = (c3786 a b) := tc_inv a b (p37968 a b)
theorem p37970 : (c6605 a b) * TCGen.eval a b TCGen.b = (c2730 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c306 a b)) (p8823 a b)) (p29787 a b)) (p971 a b)) (p36915 a b)) (p16065 a b)) (p36956 a b)) (p26452 a b)) (p26454 a b)) (path_step a b (path_step a b (path_step a b (path_nil a b (c306 a b)) (p9019 a b)) (p9021 a b)) (p29854 a b)) rfl
theorem p37971 : (c6605 a b) = (c5560 a b) := tc_col_i a b (p37970 a b) (p21747 a b) rfl
theorem p37972 : (c5560 a b) = (c6605 a b) := tc_sym (p37971 a b)
theorem p37973 : (c6605 a b) = (c5560 a b) := tc_sym (p37972 a b)
theorem p37974 : (c5560 a b) = (c6605 a b) := tc_sym (p37973 a b)
theorem p37975 : (c5561 a b) = (c6470 a b) := tc_col a b (p37974 a b) (p21749 a b) (p28973 a b)
theorem p37976 : (c6470 a b) = (c5561 a b) := tc_sym (p37975 a b)
theorem p37977 : (c5560 a b) = (c6605 a b) := tc_sym (p37973 a b)
theorem p37978 : (c5560 a b) * TCGen.eval a b TCGen.A = (c6604 a b) := tc_cong a b (p37977 a b) (p26455 a b) rfl
theorem p37979 : (c6604 a b) * TCGen.eval a b TCGen.a = (c5560 a b) := tc_inv a b (p37978 a b)
theorem p37980 : (c5560 a b) = (c6605 a b) := tc_sym (p37973 a b)
theorem p37981 : (c5569 a b) = (c6635 a b) := tc_col a b (p37980 a b) (p21769 a b) (p28976 a b)
theorem p37982 : (c6635 a b) = (c5569 a b) := tc_sym (p37981 a b)
theorem p37983 : (c5561 a b) = (c6470 a b) := tc_sym (p37976 a b)
theorem p37984 : (c5562 a b) = (c6467 a b) := tc_col a b (p37983 a b) (p21751 a b) (p26032 a b)
theorem p37985 : (c6467 a b) = (c5562 a b) := tc_sym (p37984 a b)
theorem p37986 : (c5561 a b) = (c6470 a b) := tc_sym (p37976 a b)
theorem p37987 : (c5561 a b) * TCGen.eval a b TCGen.B = (c6471 a b) := tc_cong a b (p37986 a b) (p26033 a b) rfl
theorem p37988 : (c6471 a b) * TCGen.eval a b TCGen.b = (c5561 a b) := tc_inv a b (p37987 a b)
theorem p37989 : (c5569 a b) = (c6635 a b) := tc_sym (p37982 a b)
theorem p37990 : (c7134 a b) = (c6634 a b) := tc_col a b (p37989 a b) (p29680 a b) (p26535 a b)
theorem p37991 : (c6634 a b) = (c7134 a b) := tc_sym (p37990 a b)
theorem p37992 : (c7134 a b) = (c6634 a b) := tc_sym (p37991 a b)
theorem p37993 : (c5562 a b) = (c6467 a b) := tc_sym (p37985 a b)
theorem p37994 : (c5563 a b) = (c6544 a b) := tc_col a b (p37993 a b) (p21753 a b) (p28957 a b)
theorem p37995 : (c6544 a b) = (c5563 a b) := tc_sym (p37994 a b)
theorem p37996 : (c5562 a b) = (c6467 a b) := tc_sym (p37985 a b)
theorem p37997 : (c5562 a b) * TCGen.eval a b TCGen.A = (c2014 a b) := tc_cong a b (p37996 a b) (p26024 a b) rfl
theorem p37998 : (c2014 a b) * TCGen.eval a b TCGen.a = (c5562 a b) := tc_inv a b (p37997 a b)
theorem p37999 : (c5562 a b) = (c6467 a b) := tc_sym (p37985 a b)
theorem p38000 : (c5562 a b) * TCGen.eval a b TCGen.b = (c6468 a b) := tc_cong a b (p37999 a b) (p26025 a b) rfl
theorem p38001 : (c6468 a b) * TCGen.eval a b TCGen.B = (c5562 a b) := tc_inv a b (p38000 a b)
theorem p38002 : (c6634 a b) = (c7134 a b) := tc_sym (p37992 a b)
theorem p38003 : (c6634 a b) * TCGen.eval a b TCGen.a = (c7135 a b) := tc_cong a b (p38002 a b) (p29682 a b) rfl
theorem p38004 : (c7135 a b) * TCGen.eval a b TCGen.A = (c6634 a b) := tc_inv a b (p38003 a b)
theorem p38005 : (c6634 a b) = (c7134 a b) := tc_sym (p37992 a b)
theorem p38006 : (c6634 a b) * TCGen.eval a b TCGen.A = (c5569 a b) := tc_cong a b (p38005 a b) (p29681 a b) rfl
theorem p38007 : (c5569 a b) * TCGen.eval a b TCGen.a = (c6634 a b) := tc_inv a b (p38006 a b)
theorem p38008 : (c6634 a b) = (c7134 a b) := tc_sym (p37992 a b)
theorem p38009 : (c6633 a b) = (c7557 a b) := tc_col a b (p38008 a b) (p26533 a b) (p35928 a b)
theorem p38010 : (c7557 a b) = (c6633 a b) := tc_sym (p38009 a b)
theorem p38011 : (c5563 a b) = (c6544 a b) := tc_sym (p37995 a b)
theorem p38012 : (c5563 a b) * TCGen.eval a b TCGen.a = (c2013 a b) := tc_cong a b (p38011 a b) (p26247 a b) rfl
theorem p38013 : (c2013 a b) * TCGen.eval a b TCGen.A = (c5563 a b) := tc_inv a b (p38012 a b)
theorem p38014 : (c5563 a b) = (c6544 a b) := tc_sym (p37995 a b)
theorem p38015 : (c5563 a b) * TCGen.eval a b TCGen.b = (c6551 a b) := tc_cong a b (p38014 a b) (p26274 a b) rfl
theorem p38016 : (c6551 a b) * TCGen.eval a b TCGen.B = (c5563 a b) := tc_inv a b (p38015 a b)
theorem p38017 : (c5563 a b) = (c6544 a b) := tc_sym (p37995 a b)
theorem p38018 : (c5287 a b) = (c6543 a b) := tc_col a b (p38017 a b) (p21755 a b) (p26246 a b)
theorem p38019 : (c6543 a b) = (c5287 a b) := tc_sym (p38018 a b)
theorem p38020 : (c6633 a b) = (c7557 a b) := tc_sym (p38010 a b)
theorem p38021 : (c6633 a b) * TCGen.eval a b TCGen.a = (c7556 a b) := tc_cong a b (p38020 a b) (p33357 a b) rfl
theorem p38022 : (c7556 a b) * TCGen.eval a b TCGen.A = (c6633 a b) := tc_inv a b (p38021 a b)
theorem p38023 : (c5287 a b) = (c6543 a b) := tc_sym (p38019 a b)
theorem p38024 : (c5287 a b) * TCGen.eval a b TCGen.A = (c6594 a b) := tc_cong a b (p38023 a b) (p26401 a b) rfl
theorem p38025 : (c6594 a b) * TCGen.eval a b TCGen.a = (c5287 a b) := tc_inv a b (p38024 a b)
theorem p38026 : (c5287 a b) = (c6543 a b) := tc_sym (p38019 a b)
theorem p38027 : (c5287 a b) * TCGen.eval a b TCGen.B = (c6542 a b) := tc_cong a b (p38026 a b) (p26244 a b) rfl
theorem p38028 : (c6542 a b) * TCGen.eval a b TCGen.b = (c5287 a b) := tc_inv a b (p38027 a b)
theorem p38029 : (c6725 a b) * TCGen.eval a b TCGen.b = (c2215 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c306 a b)) (p8823 a b)) (p29787 a b)) (p971 a b)) (p9321 a b)) (p11662 a b)) (p36817 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c306 a b)) (p9019 a b)) (p19535 a b)) (p3742 a b)) (p22828 a b)) (p22838 a b)) (p22954 a b)) (p6162 a b)) (p14161 a b)) (p11981 a b)) rfl
theorem p38031 : (c6724 a b) * TCGen.eval a b TCGen.B = (c2044 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c306 a b)) (p8823 a b)) (p29787 a b)) (p29784 a b)) (p29777 a b)) (p11662 a b)) (p36817 a b)) (p27064 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c306 a b)) (p806 a b)) (p19545 a b)) (p3742 a b)) (p22828 a b)) (p6534 a b)) (p6160 a b)) (p6162 a b)) (p14161 a b)) rfl
theorem p38032 : (c6724 a b) = (c6159 a b) := tc_col_i a b (p38031 a b) (p24518 a b) rfl
theorem p38033 : (c6159 a b) = (c6724 a b) := tc_sym (p38032 a b)
theorem p38034 : (c6724 a b) = (c6159 a b) := tc_sym (p38033 a b)
theorem p38035 : (c6159 a b) = (c6724 a b) := tc_sym (p38034 a b)
theorem p38036 : (c6160 a b) = (c6723 a b) := tc_col a b (p38035 a b) (p24520 a b) (p27062 a b)
theorem p38037 : (c6723 a b) = (c6160 a b) := tc_sym (p38036 a b)
theorem p38038 : (c6159 a b) = (c6724 a b) := tc_sym (p38034 a b)
theorem p38039 : (c6159 a b) * TCGen.eval a b TCGen.b = (c6725 a b) := tc_cong a b (p38038 a b) (p27063 a b) rfl
theorem p38040 : (c6725 a b) * TCGen.eval a b TCGen.B = (c6159 a b) := tc_inv a b (p38039 a b)
theorem p38041 : (c6160 a b) = (c6723 a b) := tc_sym (p38037 a b)
theorem p38042 : (c6160 a b) * TCGen.eval a b TCGen.A = (c6998 a b) := tc_cong a b (p38041 a b) (p36135 a b) rfl
theorem p38044 : (c6160 a b) = (c6723 a b) := tc_sym (p38037 a b)
theorem p38045 : (c6161 a b) = (c5221 a b) := tc_col a b (p38044 a b) (p24522 a b) (p36138 a b)
theorem p38046 : (c5221 a b) = (c6161 a b) := tc_sym (p38045 a b)
theorem p38047 : (c6161 a b) = (c5221 a b) := tc_sym (p38046 a b)
theorem p38048 : (c5221 a b) = (c6161 a b) := tc_sym (p38047 a b)
theorem p38049 : (c4802 a b) = (c6162 a b) := tc_col a b (p38048 a b) (p36082 a b) (p24524 a b)
theorem p38050 : (c6162 a b) = (c4802 a b) := tc_sym (p38049 a b)
theorem p38051 : (c5221 a b) = (c6161 a b) := tc_sym (p38047 a b)
theorem p38052 : (c5221 a b) * TCGen.eval a b TCGen.b = (c6160 a b) := tc_cong a b (p38051 a b) (p24523 a b) rfl
theorem p38054 : (c4802 a b) = (c6162 a b) := tc_sym (p38050 a b)
theorem p38055 : (c5223 a b) = (c6163 a b) := tc_col a b (p38054 a b) (p36026 a b) (p24526 a b)
theorem p38056 : (c6163 a b) = (c5223 a b) := tc_sym (p38055 a b)
theorem p38057 : (c5223 a b) = (c6163 a b) := tc_sym (p38056 a b)
theorem p38058 : (c7916 a b) = (c6164 a b) := tc_col a b (p38057 a b) (p37920 a b) (p24528 a b)
theorem p38059 : (c6164 a b) = (c7916 a b) := tc_sym (p38058 a b)
theorem p38060 : (c7916 a b) = (c6164 a b) := tc_sym (p38059 a b)
theorem p38061 : (c6164 a b) = (c7916 a b) := tc_sym (p38060 a b)
theorem p38062 : (c6164 a b) * TCGen.eval a b TCGen.a = (c5223 a b) := tc_cong a b (p38061 a b) (p37919 a b) rfl
theorem p38064 : (c6164 a b) = (c7916 a b) := tc_sym (p38060 a b)
theorem p38065 : (c6164 a b) * TCGen.eval a b TCGen.b = (c7915 a b) := tc_cong a b (p38064 a b) (p37918 a b) rfl
theorem p38067 : (c6884 a b) * TCGen.eval a b TCGen.B = (c7924 a b) := rfl
theorem p38068 : (c7924 a b) * TCGen.eval a b TCGen.b = (c6884 a b) := tc_inv a b (p38067 a b)
theorem p38069 : (c7924 a b) * TCGen.eval a b TCGen.a = (c7925 a b) := rfl
theorem p38070 : (c7925 a b) * TCGen.eval a b TCGen.A = (c7924 a b) := tc_inv a b (p38069 a b)
theorem p38071 : (c7925 a b) * TCGen.eval a b TCGen.B = (c7926 a b) := rfl
theorem p38072 : (c7926 a b) * TCGen.eval a b TCGen.b = (c7925 a b) := tc_inv a b (p38071 a b)
theorem p38073 : (c7926 a b) * TCGen.eval a b TCGen.B = (c1464 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.B, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c306 a b)) (p8823 a b)) (p8918 a b)) (p29839 a b)) (p29851 a b)) (p29803 a b)) (p12361 a b)) (p27631 a b)) (p38067 a b)) (p38069 a b)) (p38071 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c306 a b)) (p806 a b)) (p19545 a b)) (p19536 a b)) (p9021 a b)) (p36860 a b)) rfl
theorem p38074 : (c1464 a b) * TCGen.eval a b TCGen.b = (c7926 a b) := tc_inv a b (p38073 a b)
theorem p38075 : (c2823 a b) * TCGen.eval a b TCGen.B = (c7927 a b) := rfl
theorem p38076 : (c7927 a b) * TCGen.eval a b TCGen.b = (c2823 a b) := tc_inv a b (p38075 a b)
theorem p38078 : (c1448 a b) * TCGen.eval a b TCGen.b = (c7928 a b) := rfl
theorem p38079 : (c7928 a b) * TCGen.eval a b TCGen.B = (c1448 a b) := tc_inv a b (p38078 a b)
theorem p38080 : (c7928 a b) * TCGen.eval a b TCGen.b = (c7929 a b) := rfl
theorem p38081 : (c7929 a b) * TCGen.eval a b TCGen.B = (c7928 a b) := tc_inv a b (p38080 a b)
theorem p38082 : (c7929 a b) * TCGen.eval a b TCGen.a = (c7927 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c307 a b)) (p9770 a b)) (p3937 a b)) (p28695 a b)) (p4341 a b)) (p38078 a b)) (p38080 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c307 a b)) (p807 a b)) (p9019 a b)) (p9021 a b)) (p9299 a b)) (p38075 a b)) rfl
theorem p38083 : (c7927 a b) * TCGen.eval a b TCGen.A = (c7929 a b) := tc_inv a b (p38082 a b)
theorem p38084 : (c6570 a b) * TCGen.eval a b TCGen.B = (c1464 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.B, TCGen.B, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.b] [TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c307 a b)) (p9770 a b)) (p20706 a b)) (p28662 a b)) (p4341 a b)) (p4339 a b)) (p26313 a b)) (p26315 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c307 a b)) (p19545 a b)) (p19536 a b)) (p9021 a b)) (p36860 a b)) rfl
theorem p38085 : (c6570 a b) = (c7926 a b) := tc_col_i a b (p38084 a b) (p38074 a b) rfl
theorem p38086 : (c7926 a b) = (c6570 a b) := tc_sym (p38085 a b)
theorem p38087 : (c6570 a b) = (c7926 a b) := tc_sym (p38086 a b)
theorem p38088 : (c6571 a b) = (c7925 a b) := tc_col a b (p38087 a b) (p26317 a b) (p38072 a b)
theorem p38089 : (c7925 a b) = (c6571 a b) := tc_sym (p38088 a b)
theorem p38090 : (c6570 a b) = (c7926 a b) := tc_sym (p38086 a b)
theorem p38091 : (c6570 a b) * TCGen.eval a b TCGen.B = (c1464 a b) := tc_cong a b (p38090 a b) (p38073 a b) rfl
theorem p38092 : (c1464 a b) * TCGen.eval a b TCGen.b = (c6570 a b) := tc_inv a b (p38091 a b)
theorem p38093 : (c6571 a b) = (c7925 a b) := tc_sym (p38089 a b)
theorem p38094 : (c6572 a b) = (c7924 a b) := tc_col a b (p38093 a b) (p26319 a b) (p38070 a b)
theorem p38095 : (c7924 a b) = (c6572 a b) := tc_sym (p38094 a b)
theorem p38096 : (c6572 a b) = (c7924 a b) := tc_sym (p38095 a b)
theorem p38097 : (c6572 a b) * TCGen.eval a b TCGen.b = (c6884 a b) := tc_cong a b (p38096 a b) (p38068 a b) rfl
theorem p38098 : (c6884 a b) * TCGen.eval a b TCGen.B = (c6572 a b) := tc_inv a b (p38097 a b)
theorem p38099 : (c7135 a b) * TCGen.eval a b TCGen.a = (c7930 a b) := rfl
theorem p38101 : (c7930 a b) * TCGen.eval a b TCGen.a = (c5569 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c307 a b)) (p9770 a b)) (p19589 a b)) (p2168 a b)) (p4573 a b)) (p2169 a b)) (p14097 a b)) (p21795 a b)) (p29690 a b)) (p38099 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c307 a b)) (p807 a b)) (p9019 a b)) (p9021 a b)) (p29854 a b)) (p21747 a b)) (p21769 a b)) rfl
theorem p38102 : (c5569 a b) * TCGen.eval a b TCGen.A = (c7930 a b) := tc_inv a b (p38101 a b)
theorem p38103 : (c3030 a b) * TCGen.eval a b TCGen.a = (c7931 a b) := rfl
theorem p38104 : (c7931 a b) * TCGen.eval a b TCGen.A = (c3030 a b) := tc_inv a b (p38103 a b)
theorem p38105 : (c7931 a b) * TCGen.eval a b TCGen.B = (c7932 a b) := rfl
theorem p38106 : (c7932 a b) * TCGen.eval a b TCGen.b = (c7931 a b) := tc_inv a b (p38105 a b)
theorem p38107 : (c7932 a b) * TCGen.eval a b TCGen.a = (c7933 a b) := rfl
theorem p38108 : (c7933 a b) * TCGen.eval a b TCGen.A = (c7932 a b) := tc_inv a b (p38107 a b)
theorem p38109 : (c7933 a b) * TCGen.eval a b TCGen.b = (c1738 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c307 a b)) (p9770 a b)) (p3937 a b)) (p19573 a b)) (p4136 a b)) (p36197 a b)) (p9950 a b)) (p38103 a b)) (p38105 a b)) (p38107 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c307 a b)) (p19545 a b)) (p3742 a b)) (p3744 a b)) (p11373 a b)) (p20428 a b)) (p5394 a b)) rfl
theorem p38110 : (c1738 a b) * TCGen.eval a b TCGen.B = (c7933 a b) := tc_inv a b (p38109 a b)
theorem p38111 : (c747 a b) * TCGen.eval a b TCGen.b = (c6713 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c307 a b)) (p9770 a b)) (p3937 a b)) (p3939 a b)) (p1819 a b)) (p19236 a b)) (p2092 a b)) (p2207 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c307 a b)) (p807 a b)) (p8823 a b)) (p8918 a b)) (p29846 a b)) (p23700 a b)) (p23702 a b)) (p36874 a b)) (p26858 a b)) rfl
theorem p38112 : (c6713 a b) * TCGen.eval a b TCGen.B = (c747 a b) := tc_inv a b (p38111 a b)
theorem p38113 : (c4803 a b) * TCGen.eval a b TCGen.a = (c7934 a b) := rfl
theorem p38114 : (c7934 a b) * TCGen.eval a b TCGen.A = (c4803 a b) := tc_inv a b (p38113 a b)
theorem p38115 : (c7934 a b) * TCGen.eval a b TCGen.b = (c5016 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c310 a b)) (p19592 a b)) (p299 a b)) (p301 a b)) (p18606 a b)) (p1941 a b)) (p26918 a b)) (p6737 a b)) (p16480 a b)) (p16482 a b)) (p38113 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c310 a b)) (p19601 a b)) (p28605 a b)) (p28601 a b)) (p18465 a b)) (p18467 a b)) rfl
theorem p38117 : (c7934 a b) * TCGen.eval a b TCGen.B = (c3218 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c310 a b)) (p19592 a b)) (p299 a b)) (p19444 a b)) (p19446 a b)) (p1941 a b)) (p26918 a b)) (p26912 a b)) (p36027 a b)) (p16482 a b)) (p38113 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c310 a b)) (p814 a b)) (p28651 a b)) (p28601 a b)) (p18465 a b)) (p10490 a b)) rfl
theorem p38118 : (c7934 a b) = (c4491 a b) := tc_col_i a b (p38117 a b) (p35728 a b) rfl
theorem p38119 : (c4491 a b) = (c7934 a b) := tc_sym (p38118 a b)
theorem p38120 : (c7934 a b) = (c4491 a b) := tc_sym (p38119 a b)
theorem p38121 : (c4491 a b) = (c7934 a b) := tc_sym (p38120 a b)
theorem p38122 : (c4491 a b) * TCGen.eval a b TCGen.A = (c4803 a b) := tc_cong a b (p38121 a b) (p38114 a b) rfl
theorem p38123 : (c4803 a b) * TCGen.eval a b TCGen.a = (c4491 a b) := tc_inv a b (p38122 a b)
theorem p38124 : (c4491 a b) = (c7934 a b) := tc_sym (p38120 a b)
theorem p38125 : (c6111 a b) = (c5016 a b) := tc_col a b (p38124 a b) (p29767 a b) (p38115 a b)
theorem p38126 : (c5016 a b) = (c6111 a b) := tc_sym (p38125 a b)
theorem p38127 : (c6111 a b) = (c5016 a b) := tc_sym (p38126 a b)
theorem p38128 : (c5016 a b) = (c6111 a b) := tc_sym (p38127 a b)
theorem p38129 : (c5016 a b) * TCGen.eval a b TCGen.a = (c6110 a b) := tc_cong a b (p38128 a b) (p24388 a b) rfl
theorem p38130 : (c6110 a b) * TCGen.eval a b TCGen.A = (c5016 a b) := tc_inv a b (p38129 a b)
theorem p38131 : (c5016 a b) = (c6111 a b) := tc_sym (p38127 a b)
theorem p38132 : (c3219 a b) = (c6357 a b) := tc_col a b (p38131 a b) (p18468 a b) (p25269 a b)
theorem p38133 : (c6357 a b) = (c3219 a b) := tc_sym (p38132 a b)
theorem p38134 : (c5016 a b) = (c6111 a b) := tc_sym (p38127 a b)
theorem p38135 : (c5016 a b) * TCGen.eval a b TCGen.B = (c4491 a b) := tc_cong a b (p38134 a b) (p29768 a b) rfl
theorem p38136 : (c4491 a b) * TCGen.eval a b TCGen.b = (c5016 a b) := tc_inv a b (p38135 a b)
theorem p38137 : (c3219 a b) = (c6357 a b) := tc_sym (p38133 a b)
theorem p38138 : (c2829 a b) = (c6356 a b) := tc_col a b (p38137 a b) (p18464 a b) (p25154 a b)
theorem p38139 : (c6356 a b) = (c2829 a b) := tc_sym (p38138 a b)
theorem p38140 : (c2829 a b) = (c6356 a b) := tc_sym (p38139 a b)
theorem p38141 : (c2560 a b) = (c6355 a b) := tc_col a b (p38140 a b) (p9312 a b) (p25152 a b)
theorem p38142 : (c6355 a b) = (c2560 a b) := tc_sym (p38141 a b)
theorem p38143 : (c2560 a b) = (c6355 a b) := tc_sym (p38142 a b)
theorem p38144 : (c833 a b) = (c6354 a b) := tc_col a b (p38143 a b) (p20838 a b) (p25150 a b)
theorem p38145 : (c6354 a b) = (c833 a b) := tc_sym (p38144 a b)
theorem p38146 : (c833 a b) = (c6354 a b) := tc_sym (p38145 a b)
theorem p38147 : (c832 a b) = (c6089 a b) := tc_col a b (p38146 a b) (p2453 a b) (p25148 a b)
theorem p38148 : (c6089 a b) = (c832 a b) := tc_sym (p38147 a b)
theorem p38149 : (c832 a b) = (c6089 a b) := tc_sym (p38148 a b)
theorem p38150 : (c5433 a b) = (c5979 a b) := tc_col a b (p38149 a b) (p21053 a b) (p24327 a b)
theorem p38151 : (c5979 a b) = (c5433 a b) := tc_sym (p38150 a b)
theorem p38152 : (c832 a b) = (c6089 a b) := tc_sym (p38148 a b)
theorem p38153 : (c831 a b) = (c6088 a b) := tc_col a b (p38152 a b) (p2451 a b) (p24326 a b)
theorem p38154 : (c6088 a b) = (c831 a b) := tc_sym (p38153 a b)
theorem p38155 : (c832 a b) = (c6089 a b) := tc_sym (p38148 a b)
theorem p38156 : (c7772 a b) = (c3041 a b) := tc_col a b (p38155 a b) (p37247 a b) (p25108 a b)
theorem p38157 : (c3041 a b) = (c7772 a b) := tc_sym (p38156 a b)
theorem p38158 : (c7772 a b) = (c3041 a b) := tc_sym (p38157 a b)
theorem p38159 : (c5433 a b) = (c5979 a b) := tc_sym (p38151 a b)
theorem p38160 : (c5434 a b) = (c6174 a b) := tc_col a b (p38159 a b) (p21055 a b) (p24559 a b)
theorem p38161 : (c6174 a b) = (c5434 a b) := tc_sym (p38160 a b)
theorem p38162 : (c5433 a b) = (c5979 a b) := tc_sym (p38151 a b)
theorem p38163 : (c5433 a b) * TCGen.eval a b TCGen.b = (c5980 a b) := tc_cong a b (p38162 a b) (p23958 a b) rfl
theorem p38164 : (c5980 a b) * TCGen.eval a b TCGen.B = (c5433 a b) := tc_inv a b (p38163 a b)
theorem p38165 : (c5433 a b) = (c5979 a b) := tc_sym (p38151 a b)
theorem p38166 : (c5433 a b) * TCGen.eval a b TCGen.B = (c3060 a b) := tc_cong a b (p38165 a b) (p23957 a b) rfl
theorem p38167 : (c3060 a b) * TCGen.eval a b TCGen.b = (c5433 a b) := tc_inv a b (p38166 a b)
theorem p38168 : (c831 a b) = (c6088 a b) := tc_sym (p38154 a b)
theorem p38169 : (c830 a b) = (c6087 a b) := tc_col a b (p38168 a b) (p2449 a b) (p24324 a b)
theorem p38170 : (c6087 a b) = (c830 a b) := tc_sym (p38169 a b)
theorem p38171 : (c3041 a b) = (c7772 a b) := tc_sym (p38158 a b)
theorem p38172 : (c3040 a b) = (c7771 a b) := tc_col a b (p38171 a b) (p9974 a b) (p37245 a b)
theorem p38173 : (c7771 a b) = (c3040 a b) := tc_sym (p38172 a b)
theorem p38174 : (c3041 a b) = (c7772 a b) := tc_sym (p38158 a b)
theorem p38175 : (c3041 a b) * TCGen.eval a b TCGen.B = (c832 a b) := tc_cong a b (p38174 a b) (p37246 a b) rfl
theorem p38176 : (c832 a b) * TCGen.eval a b TCGen.b = (c3041 a b) := tc_inv a b (p38175 a b)
theorem p38177 : (c5434 a b) = (c6174 a b) := tc_sym (p38161 a b)
theorem p38178 : (c5434 a b) * TCGen.eval a b TCGen.a = (c6225 a b) := tc_cong a b (p38177 a b) (p24701 a b) rfl
theorem p38180 : (c5434 a b) = (c6174 a b) := tc_sym (p38161 a b)
theorem p38181 : (c5435 a b) = (c6061 a b) := tc_col a b (p38180 a b) (p21057 a b) (p24574 a b)
theorem p38182 : (c6061 a b) = (c5435 a b) := tc_sym (p38181 a b)
theorem p38183 : (c5434 a b) = (c6174 a b) := tc_sym (p38161 a b)
theorem p38184 : (c5434 a b) * TCGen.eval a b TCGen.B = (c6342 a b) := tc_cong a b (p38183 a b) (p25119 a b) rfl
theorem p38185 : (c6342 a b) * TCGen.eval a b TCGen.b = (c5434 a b) := tc_inv a b (p38184 a b)
theorem p38186 : (c830 a b) = (c6087 a b) := tc_sym (p38170 a b)
theorem p38187 : (c829 a b) = (c6086 a b) := tc_col a b (p38186 a b) (p2447 a b) (p24322 a b)
theorem p38188 : (c6086 a b) = (c829 a b) := tc_sym (p38187 a b)
theorem p38189 : (c3040 a b) = (c7771 a b) := tc_sym (p38173 a b)
theorem p38190 : (c3084 a b) = (c7770 a b) := tc_col a b (p38189 a b) (p10091 a b) (p37243 a b)
theorem p38191 : (c7770 a b) = (c3084 a b) := tc_sym (p38190 a b)
theorem p38192 : (c5435 a b) = (c6061 a b) := tc_sym (p38182 a b)
theorem p38193 : (c5435 a b) * TCGen.eval a b TCGen.a = (c2103 a b) := tc_cong a b (p38192 a b) (p24256 a b) rfl
theorem p38194 : (c2103 a b) * TCGen.eval a b TCGen.A = (c5435 a b) := tc_inv a b (p38193 a b)
theorem p38195 : (c5435 a b) = (c6061 a b) := tc_sym (p38182 a b)
theorem p38196 : (c5435 a b) * TCGen.eval a b TCGen.A = (c6176 a b) := tc_cong a b (p38195 a b) (p24570 a b) rfl
theorem p38197 : (c6176 a b) * TCGen.eval a b TCGen.a = (c5435 a b) := tc_inv a b (p38196 a b)
theorem p38198 : (c5435 a b) = (c6061 a b) := tc_sym (p38182 a b)
theorem p38199 : (c5436 a b) = (c6060 a b) := tc_col a b (p38198 a b) (p21059 a b) (p24255 a b)
theorem p38200 : (c6060 a b) = (c5436 a b) := tc_sym (p38199 a b)
theorem p38201 : (c829 a b) = (c6086 a b) := tc_sym (p38188 a b)
theorem p38202 : (c829 a b) * TCGen.eval a b TCGen.A = (c6085 a b) := tc_cong a b (p38201 a b) (p24320 a b) rfl
theorem p38203 : (c6085 a b) * TCGen.eval a b TCGen.a = (c829 a b) := tc_inv a b (p38202 a b)
theorem p38204 : (c3084 a b) = (c7770 a b) := tc_sym (p38191 a b)
theorem p38205 : (c3083 a b) = (c7769 a b) := tc_col a b (p38204 a b) (p10089 a b) (p37241 a b)
theorem p38206 : (c7769 a b) = (c3083 a b) := tc_sym (p38205 a b)
theorem p38207 : (c5436 a b) = (c6060 a b) := tc_sym (p38200 a b)
theorem p38208 : (c4138 a b) = (c6391 a b) := tc_col a b (p38207 a b) (p21061 a b) (p25407 a b)
theorem p38209 : (c6391 a b) = (c4138 a b) := tc_sym (p38208 a b)
theorem p38210 : (c5436 a b) = (c6060 a b) := tc_sym (p38200 a b)
theorem p38211 : (c5436 a b) * TCGen.eval a b TCGen.A = (c6059 a b) := tc_cong a b (p38210 a b) (p24253 a b) rfl
theorem p38213 : (c5436 a b) = (c6060 a b) := tc_sym (p38200 a b)
theorem p38214 : (c5439 a b) = (c6342 a b) := tc_col a b (p38213 a b) (p21271 a b) (p25160 a b)
theorem p38215 : (c6342 a b) = (c5439 a b) := tc_sym (p38214 a b)
theorem p38216 : (c3083 a b) = (c7769 a b) := tc_sym (p38206 a b)
theorem p38217 : (c3083 a b) * TCGen.eval a b TCGen.b = (c7765 a b) := tc_cong a b (p38216 a b) (p37687 a b) rfl
theorem p38218 : (c7765 a b) * TCGen.eval a b TCGen.B = (c3083 a b) := tc_inv a b (p38217 a b)
theorem p38219 : (c4138 a b) = (c6391 a b) := tc_sym (p38209 a b)
theorem p38220 : (c4137 a b) = (c6390 a b) := tc_col a b (p38219 a b) (p14183 a b) (p25405 a b)
theorem p38221 : (c6390 a b) = (c4137 a b) := tc_sym (p38220 a b)
theorem p38222 : (c5439 a b) = (c6342 a b) := tc_sym (p38215 a b)
theorem p38223 : (c5439 a b) * TCGen.eval a b TCGen.a = (c6343 a b) := tc_cong a b (p38222 a b) (p25121 a b) rfl
theorem p38225 : (c5439 a b) = (c6342 a b) := tc_sym (p38215 a b)
theorem p38226 : (c5438 a b) = (c5434 a b) := tc_col a b (p38225 a b) (p21070 a b) (p38185 a b)
theorem p38227 : (c5434 a b) = (c5438 a b) := tc_sym (p38226 a b)
theorem p38228 : (c5438 a b) = (c5434 a b) := tc_sym (p38227 a b)
theorem p38229 : (c4137 a b) = (c6390 a b) := tc_sym (p38221 a b)
theorem p38230 : (c2143 a b) = (c6389 a b) := tc_col a b (p38229 a b) (p26891 a b) (p25403 a b)
theorem p38231 : (c6389 a b) = (c2143 a b) := tc_sym (p38230 a b)
theorem p38232 : (c5434 a b) = (c5438 a b) := tc_sym (p38228 a b)
theorem p38233 : (c5433 a b) = (c5437 a b) := tc_col a b (p38232 a b) (p21056 a b) (p21068 a b)
theorem p38234 : (c5437 a b) = (c5433 a b) := tc_sym (p38233 a b)
theorem p38238 : (c2143 a b) = (c6389 a b) := tc_sym (p38231 a b)
theorem p38239 : (c4802 a b) = (c6388 a b) := tc_col a b (p38238 a b) (p16480 a b) (p25401 a b)
theorem p38240 : (c6388 a b) = (c4802 a b) := tc_sym (p38239 a b)
theorem p38241 : (c5433 a b) = (c5437 a b) := tc_sym (p38234 a b)
theorem p38242 : (c832 a b) = (c821 a b) := tc_col a b (p38241 a b) (p21054 a b) (p21066 a b)
theorem p38243 : (c821 a b) = (c832 a b) := tc_sym (p38242 a b)
theorem p38244 : (c832 a b) = (c821 a b) := tc_sym (p38243 a b)
theorem p38245 : (c4802 a b) = (c6388 a b) := tc_sym (p38240 a b)
theorem p38246 : (c4803 a b) = (c6387 a b) := tc_col a b (p38245 a b) (p16482 a b) (p25399 a b)
theorem p38247 : (c6387 a b) = (c4803 a b) := tc_sym (p38246 a b)
theorem p38248 : (c821 a b) = (c832 a b) := tc_sym (p38244 a b)
theorem p38249 : (c821 a b) * TCGen.eval a b TCGen.a = (c5433 a b) := tc_cong a b (p38248 a b) (p21053 a b) rfl
theorem p38250 : (c5433 a b) * TCGen.eval a b TCGen.A = (c821 a b) := tc_inv a b (p38249 a b)
theorem p38251 : (c821 a b) = (c832 a b) := tc_sym (p38244 a b)
theorem p38252 : (c820 a b) = (c831 a b) := tc_col a b (p38251 a b) (p2425 a b) (p2451 a b)
theorem p38253 : (c831 a b) = (c820 a b) := tc_sym (p38252 a b)
theorem p38254 : (c821 a b) = (c832 a b) := tc_sym (p38244 a b)
theorem p38255 : (c822 a b) = (c3041 a b) := tc_col a b (p38254 a b) (p2426 a b) (p38176 a b)
theorem p38256 : (c3041 a b) = (c822 a b) := tc_sym (p38255 a b)
theorem p38257 : (c821 a b) = (c832 a b) := tc_sym (p38244 a b)
theorem p38258 : (c821 a b) * TCGen.eval a b TCGen.B = (c833 a b) := tc_cong a b (p38257 a b) (p2452 a b) rfl
theorem p38259 : (c833 a b) * TCGen.eval a b TCGen.b = (c821 a b) := tc_inv a b (p38258 a b)
theorem p38260 : (c4803 a b) = (c6387 a b) := tc_sym (p38247 a b)
theorem p38261 : (c4804 a b) = (c6386 a b) := tc_col a b (p38260 a b) (p16484 a b) (p25397 a b)
theorem p38262 : (c6386 a b) = (c4804 a b) := tc_sym (p38261 a b)
theorem p38263 : (c820 a b) = (c831 a b) := tc_sym (p38253 a b)
theorem p38264 : (c819 a b) = (c830 a b) := tc_col a b (p38263 a b) (p2423 a b) (p2449 a b)
theorem p38265 : (c830 a b) = (c819 a b) := tc_sym (p38264 a b)
theorem p38266 : (c822 a b) = (c3041 a b) := tc_sym (p38256 a b)
theorem p38267 : (c2539 a b) = (c6349 a b) := tc_col a b (p38266 a b) (p8337 a b) (p25135 a b)
theorem p38268 : (c6349 a b) = (c2539 a b) := tc_sym (p38267 a b)
theorem p38269 : (c822 a b) = (c3041 a b) := tc_sym (p38256 a b)
theorem p38270 : (c5402 a b) = (c3040 a b) := tc_col a b (p38269 a b) (p20768 a b) (p9974 a b)
theorem p38271 : (c3040 a b) = (c5402 a b) := tc_sym (p38270 a b)
theorem p38272 : (c5402 a b) = (c3040 a b) := tc_sym (p38271 a b)
theorem p38273 : (c822 a b) = (c3041 a b) := tc_sym (p38256 a b)
theorem p38274 : (c548 a b) = (c3042 a b) := tc_col a b (p38273 a b) (p20801 a b) (p9975 a b)
theorem p38275 : (c3042 a b) = (c548 a b) := tc_sym (p38274 a b)
theorem p38276 : (c4804 a b) = (c6386 a b) := tc_sym (p38262 a b)
theorem p38277 : (c4804 a b) * TCGen.eval a b TCGen.A = (c6385 a b) := tc_cong a b (p38276 a b) (p25395 a b) rfl
theorem p38278 : (c6385 a b) * TCGen.eval a b TCGen.a = (c4804 a b) := tc_inv a b (p38277 a b)
theorem p38279 : (c819 a b) = (c830 a b) := tc_sym (p38265 a b)
theorem p38280 : (c819 a b) * TCGen.eval a b TCGen.b = (c829 a b) := tc_cong a b (p38279 a b) (p2447 a b) rfl
theorem p38281 : (c829 a b) * TCGen.eval a b TCGen.B = (c819 a b) := tc_inv a b (p38280 a b)
theorem p38282 : (c2539 a b) = (c6349 a b) := tc_sym (p38268 a b)
theorem p38283 : (c2539 a b) * TCGen.eval a b TCGen.b = (c6350 a b) := tc_cong a b (p38282 a b) (p25137 a b) rfl
theorem p38284 : (c6350 a b) * TCGen.eval a b TCGen.B = (c2539 a b) := tc_inv a b (p38283 a b)
theorem p38285 : (c3040 a b) = (c5402 a b) := tc_sym (p38272 a b)
theorem p38286 : (c3040 a b) * TCGen.eval a b TCGen.a = (c822 a b) := tc_cong a b (p38285 a b) (p20767 a b) rfl
theorem p38287 : (c822 a b) * TCGen.eval a b TCGen.A = (c3040 a b) := tc_inv a b (p38286 a b)
theorem p38288 : (c3040 a b) = (c5402 a b) := tc_sym (p38272 a b)
theorem p38289 : (c3084 a b) = (c5401 a b) := tc_col a b (p38288 a b) (p10091 a b) (p20766 a b)
theorem p38290 : (c5401 a b) = (c3084 a b) := tc_sym (p38289 a b)
theorem p38291 : (c548 a b) = (c3042 a b) := tc_sym (p38275 a b)
theorem p38292 : (c535 a b) = (c3043 a b) := tc_col a b (p38291 a b) (p1606 a b) (p9977 a b)
theorem p38293 : (c3043 a b) = (c535 a b) := tc_sym (p38292 a b)
theorem p38294 : (c3084 a b) = (c5401 a b) := tc_sym (p38290 a b)
theorem p38295 : (c3084 a b) * TCGen.eval a b TCGen.B = (c5400 a b) := tc_cong a b (p38294 a b) (p20764 a b) rfl
theorem p38296 : (c5400 a b) * TCGen.eval a b TCGen.b = (c3084 a b) := tc_inv a b (p38295 a b)
theorem p38297 : (c535 a b) = (c3043 a b) := tc_sym (p38293 a b)
theorem p38298 : (c750 a b) = (c3044 a b) := tc_col a b (p38297 a b) (p2214 a b) (p9979 a b)
theorem p38299 : (c3044 a b) = (c750 a b) := tc_sym (p38298 a b)
theorem p38300 : (c750 a b) = (c3044 a b) := tc_sym (p38299 a b)
theorem p38301 : (c1565 a b) = (c3045 a b) := tc_col a b (p38300 a b) (p4771 a b) (p9981 a b)
theorem p38302 : (c3045 a b) = (c1565 a b) := tc_sym (p38301 a b)
theorem p38303 : (c1565 a b) = (c3045 a b) := tc_sym (p38302 a b)
theorem p38304 : (c1566 a b) = (c3046 a b) := tc_col a b (p38303 a b) (p4773 a b) (p9983 a b)
theorem p38305 : (c3046 a b) = (c1566 a b) := tc_sym (p38304 a b)
theorem p38306 : (c1566 a b) = (c3046 a b) := tc_sym (p38305 a b)
theorem p38307 : (c1682 a b) = (c3047 a b) := tc_col a b (p38306 a b) (p18597 a b) (p9985 a b)
theorem p38308 : (c3047 a b) = (c1682 a b) := tc_sym (p38307 a b)
theorem p38309 : (c1682 a b) = (c3047 a b) := tc_sym (p38308 a b)
theorem p38310 : (c1681 a b) = (c3048 a b) := tc_col a b (p38309 a b) (p5207 a b) (p9987 a b)
theorem p38311 : (c3048 a b) = (c1681 a b) := tc_sym (p38310 a b)
theorem p38312 : (c1681 a b) = (c3048 a b) := tc_sym (p38311 a b)
theorem p38313 : (c1681 a b) * TCGen.eval a b TCGen.a = (c2634 a b) := tc_cong a b (p38312 a b) (p9989 a b) rfl
theorem p38314 : (c2634 a b) * TCGen.eval a b TCGen.A = (c1681 a b) := tc_inv a b (p38313 a b)
theorem p38315 : (c2127 a b) * TCGen.eval a b TCGen.b = (c7935 a b) := rfl
theorem p38317 : (c7935 a b) * TCGen.eval a b TCGen.a = (c7936 a b) := rfl
theorem p38319 : (c7936 a b) * TCGen.eval a b TCGen.b = (c7355 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c310 a b)) (p19592 a b)) (p298 a b)) (p18012 a b)) (p11305 a b)) (p18018 a b)) (p7051 a b)) (p6704 a b)) (p38315 a b)) (p38317 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c310 a b)) (p19601 a b)) (p2617 a b)) (p4557 a b)) (p29318 a b)) (p14410 a b)) (p32208 a b)) rfl
theorem p38321 : (c5218 a b) * TCGen.eval a b TCGen.a = (c2829 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c311 a b)) (p19607 a b)) (p9071 a b)) (p15961 a b)) (p818 a b)) (p820 a b)) (p526 a b)) (p25432 a b)) (p3771 a b)) (p25467 a b)) (p10763 a b)) (p3766 a b)) (p28576 a b)) (p28569 a b)) (path_step a b (path_step a b (path_nil a b (c311 a b)) (p28651 a b)) (p28601 a b)) rfl
theorem p38322 : (c5218 a b) = (c3219 a b) := tc_col_i a b (p38321 a b) (p18465 a b) rfl
theorem p38323 : (c3219 a b) = (c5218 a b) := tc_sym (p38322 a b)
theorem p38324 : (c5218 a b) = (c3219 a b) := tc_sym (p38323 a b)
theorem p38325 : (c3219 a b) = (c5218 a b) := tc_sym (p38324 a b)
theorem p38326 : (c3219 a b) * TCGen.eval a b TCGen.A = (c2680 a b) := tc_cong a b (p38325 a b) (p28570 a b) rfl
theorem p38327 : (c2680 a b) * TCGen.eval a b TCGen.a = (c3219 a b) := tc_inv a b (p38326 a b)
theorem p38328 : (c3219 a b) = (c5218 a b) := tc_sym (p38324 a b)
theorem p38329 : (c3218 a b) = (c5219 a b) := tc_col a b (p38328 a b) (p10490 a b) (p18873 a b)
theorem p38330 : (c5219 a b) = (c3218 a b) := tc_sym (p38329 a b)
theorem p38331 : (c3219 a b) = (c5218 a b) := tc_sym (p38324 a b)
theorem p38332 : (c5016 a b) = (c5226 a b) := tc_col a b (p38331 a b) (p18467 a b) (p19357 a b)
theorem p38333 : (c5226 a b) = (c5016 a b) := tc_sym (p38332 a b)
theorem p38334 : (c3218 a b) = (c5219 a b) := tc_sym (p38330 a b)
theorem p38335 : (c4489 a b) = (c6786 a b) := tc_col a b (p38334 a b) (p35567 a b) (p27338 a b)
theorem p38336 : (c6786 a b) = (c4489 a b) := tc_sym (p38335 a b)
theorem p38337 : (c3218 a b) = (c5219 a b) := tc_sym (p38330 a b)
theorem p38338 : (c4491 a b) = (c5220 a b) := tc_col a b (p38337 a b) (p35728 a b) (p18875 a b)
theorem p38339 : (c5220 a b) = (c4491 a b) := tc_sym (p38338 a b)
theorem p38340 : (c5016 a b) = (c5226 a b) := tc_sym (p38333 a b)
theorem p38341 : (c5015 a b) = (c3136 a b) := tc_col a b (p38340 a b) (p17100 a b) (p29655 a b)
theorem p38342 : (c3136 a b) = (c5015 a b) := tc_sym (p38341 a b)
theorem p38343 : (c5015 a b) = (c3136 a b) := tc_sym (p38342 a b)
theorem p38344 : (c4489 a b) = (c6786 a b) := tc_sym (p38336 a b)
theorem p38345 : (c4488 a b) = (c6787 a b) := tc_col a b (p38344 a b) (p15301 a b) (p27340 a b)
theorem p38346 : (c6787 a b) = (c4488 a b) := tc_sym (p38345 a b)
theorem p38347 : (c4491 a b) = (c5220 a b) := tc_sym (p38339 a b)
theorem p38348 : (c4492 a b) = (c5221 a b) := tc_col a b (p38347 a b) (p15306 a b) (p18877 a b)
theorem p38349 : (c5221 a b) = (c4492 a b) := tc_sym (p38348 a b)
theorem p38350 : (c3136 a b) = (c5015 a b) := tc_sym (p38343 a b)
theorem p38351 : (c3136 a b) * TCGen.eval a b TCGen.a = (c5016 a b) := tc_cong a b (p38350 a b) (p17099 a b) rfl
theorem p38352 : (c5016 a b) * TCGen.eval a b TCGen.A = (c3136 a b) := tc_inv a b (p38351 a b)
theorem p38353 : (c3136 a b) = (c5015 a b) := tc_sym (p38343 a b)
theorem p38354 : (c3137 a b) = (c5014 a b) := tc_col a b (p38353 a b) (p10245 a b) (p17098 a b)
theorem p38355 : (c5014 a b) = (c3137 a b) := tc_sym (p38354 a b)
theorem p38356 : (c4488 a b) = (c6787 a b) := tc_sym (p38346 a b)
theorem p38357 : (c4469 a b) = (c6788 a b) := tc_col a b (p38356 a b) (p36010 a b) (p27342 a b)
theorem p38358 : (c6788 a b) = (c4469 a b) := tc_sym (p38357 a b)
theorem p38359 : (c4492 a b) = (c5221 a b) := tc_sym (p38349 a b)
theorem p38360 : (c4492 a b) * TCGen.eval a b TCGen.a = (c4802 a b) := tc_cong a b (p38359 a b) (p36082 a b) rfl
theorem p38361 : (c4802 a b) * TCGen.eval a b TCGen.A = (c4492 a b) := tc_inv a b (p38360 a b)
theorem p38362 : (c4492 a b) = (c5221 a b) := tc_sym (p38349 a b)
theorem p38363 : (c4493 a b) = (c6160 a b) := tc_col a b (p38362 a b) (p15308 a b) (p38052 a b)
theorem p38364 : (c6160 a b) = (c4493 a b) := tc_sym (p38363 a b)
theorem p38365 : (c3137 a b) = (c5014 a b) := tc_sym (p38355 a b)
theorem p38366 : (c7318 a b) = (c5013 a b) := tc_col a b (p38365 a b) (p31866 a b) (p17096 a b)
theorem p38367 : (c5013 a b) = (c7318 a b) := tc_sym (p38366 a b)
theorem p38368 : (c7318 a b) = (c5013 a b) := tc_sym (p38367 a b)
theorem p38369 : (c4469 a b) = (c6788 a b) := tc_sym (p38358 a b)
theorem p38370 : (c4223 a b) = (c6789 a b) := tc_col a b (p38369 a b) (p35377 a b) (p27344 a b)
theorem p38371 : (c6789 a b) = (c4223 a b) := tc_sym (p38370 a b)
theorem p38372 : (c4493 a b) = (c6160 a b) := tc_sym (p38364 a b)
theorem p38373 : (c4493 a b) * TCGen.eval a b TCGen.a = (c6159 a b) := tc_cong a b (p38372 a b) (p24521 a b) rfl
theorem p38374 : (c6159 a b) * TCGen.eval a b TCGen.A = (c4493 a b) := tc_inv a b (p38373 a b)
theorem p38375 : (c4493 a b) = (c6160 a b) := tc_sym (p38364 a b)
theorem p38376 : (c4202 a b) = (c6998 a b) := tc_col a b (p38375 a b) (p15310 a b) (p38042 a b)
theorem p38377 : (c6998 a b) = (c4202 a b) := tc_sym (p38376 a b)
theorem p38378 : (c5013 a b) = (c7318 a b) := tc_sym (p38368 a b)
theorem p38379 : (c5013 a b) * TCGen.eval a b TCGen.a = (c3137 a b) := tc_cong a b (p38378 a b) (p31865 a b) rfl
theorem p38380 : (c3137 a b) * TCGen.eval a b TCGen.A = (c5013 a b) := tc_inv a b (p38379 a b)
theorem p38381 : (c5013 a b) = (c7318 a b) := tc_sym (p38368 a b)
theorem p38382 : (c5013 a b) * TCGen.eval a b TCGen.A = (c7317 a b) := tc_cong a b (p38381 a b) (p31864 a b) rfl
theorem p38383 : (c7317 a b) * TCGen.eval a b TCGen.a = (c5013 a b) := tc_inv a b (p38382 a b)
theorem p38384 : (c4223 a b) = (c6789 a b) := tc_sym (p38371 a b)
theorem p38385 : (c4222 a b) = (c6790 a b) := tc_col a b (p38384 a b) (p14447 a b) (p27346 a b)
theorem p38386 : (c6790 a b) = (c4222 a b) := tc_sym (p38385 a b)
theorem p38387 : (c4202 a b) = (c6998 a b) := tc_sym (p38377 a b)
theorem p38388 : (c4201 a b) = (c6997 a b) := tc_col a b (p38387 a b) (p14389 a b) (p27956 a b)
theorem p38389 : (c6997 a b) = (c4201 a b) := tc_sym (p38388 a b)
theorem p38390 : (c4222 a b) = (c6790 a b) := tc_sym (p38386 a b)
theorem p38391 : (c4222 a b) * TCGen.eval a b TCGen.b = (c5732 a b) := tc_cong a b (p38390 a b) (p27694 a b) rfl
theorem p38392 : (c5732 a b) * TCGen.eval a b TCGen.B = (c4222 a b) := tc_inv a b (p38391 a b)
theorem p38393 : (c4222 a b) = (c6790 a b) := tc_sym (p38386 a b)
theorem p38394 : (c4221 a b) = (c6791 a b) := tc_col a b (p38393 a b) (p14445 a b) (p27348 a b)
theorem p38395 : (c6791 a b) = (c4221 a b) := tc_sym (p38394 a b)
theorem p38396 : (c4201 a b) = (c6997 a b) := tc_sym (p38389 a b)
theorem p38397 : (c4200 a b) = (c6996 a b) := tc_col a b (p38396 a b) (p14387 a b) (p27954 a b)
theorem p38398 : (c6996 a b) = (c4200 a b) := tc_sym (p38397 a b)
theorem p38399 : (c4221 a b) = (c6791 a b) := tc_sym (p38395 a b)
theorem p38400 : (c4221 a b) * TCGen.eval a b TCGen.a = (c2019 a b) := tc_cong a b (p38399 a b) (p31349 a b) rfl
theorem p38401 : (c2019 a b) * TCGen.eval a b TCGen.A = (c4221 a b) := tc_inv a b (p38400 a b)
theorem p38402 : (c4221 a b) = (c6791 a b) := tc_sym (p38395 a b)
theorem p38403 : (c4204 a b) = (c6865 a b) := tc_col a b (p38402 a b) (p14443 a b) (p27580 a b)
theorem p38404 : (c6865 a b) = (c4204 a b) := tc_sym (p38403 a b)
theorem p38405 : (c4221 a b) = (c6791 a b) := tc_sym (p38395 a b)
theorem p38406 : (c6823 a b) = (c5733 a b) := tc_col a b (p38405 a b) (p31415 a b) (p27572 a b)
theorem p38407 : (c5733 a b) = (c6823 a b) := tc_sym (p38406 a b)
theorem p38408 : (c6823 a b) = (c5733 a b) := tc_sym (p38407 a b)
theorem p38409 : (c4200 a b) = (c6996 a b) := tc_sym (p38398 a b)
theorem p38410 : (c5928 a b) = (c6913 a b) := tc_col a b (p38409 a b) (p29366 a b) (p27952 a b)
theorem p38411 : (c6913 a b) = (c5928 a b) := tc_sym (p38410 a b)
theorem p38412 : (c4200 a b) = (c6996 a b) := tc_sym (p38398 a b)
theorem p38413 : (c4200 a b) * TCGen.eval a b TCGen.B = (c7014 a b) := tc_cong a b (p38412 a b) (p27993 a b) rfl
theorem p38414 : (c7014 a b) * TCGen.eval a b TCGen.b = (c4200 a b) := tc_inv a b (p38413 a b)
theorem p38415 : (c4204 a b) = (c6865 a b) := tc_sym (p38404 a b)
theorem p38416 : (c2020 a b) = (c6876 a b) := tc_col a b (p38415 a b) (p14395 a b) (p27611 a b)
theorem p38417 : (c6876 a b) = (c2020 a b) := tc_sym (p38416 a b)
theorem p38418 : (c4204 a b) = (c6865 a b) := tc_sym (p38404 a b)
theorem p38419 : (c4204 a b) * TCGen.eval a b TCGen.b = (c6940 a b) := tc_cong a b (p38418 a b) (p27813 a b) rfl
theorem p38420 : (c6940 a b) * TCGen.eval a b TCGen.B = (c4204 a b) := tc_inv a b (p38419 a b)
theorem p38421 : (c4204 a b) = (c6865 a b) := tc_sym (p38404 a b)
theorem p38422 : (c4147 a b) = (c6864 a b) := tc_col a b (p38421 a b) (p14409 a b) (p27578 a b)
theorem p38423 : (c6864 a b) = (c4147 a b) := tc_sym (p38422 a b)
theorem p38424 : (c5733 a b) = (c6823 a b) := tc_sym (p38408 a b)
theorem p38425 : (c6911 a b) = (c6824 a b) := tc_col a b (p38424 a b) (p27695 a b) (p27441 a b)
theorem p38426 : (c6824 a b) = (c6911 a b) := tc_sym (p38425 a b)
theorem p38427 : (c6911 a b) = (c6824 a b) := tc_sym (p38426 a b)
theorem p38428 : (c5733 a b) = (c6823 a b) := tc_sym (p38408 a b)
theorem p38429 : (c5733 a b) * TCGen.eval a b TCGen.b = (c4221 a b) := tc_cong a b (p38428 a b) (p31416 a b) rfl
theorem p38430 : (c4221 a b) * TCGen.eval a b TCGen.B = (c5733 a b) := tc_inv a b (p38429 a b)
theorem p38431 : (c5928 a b) = (c6913 a b) := tc_sym (p38411 a b)
theorem p38432 : (c5928 a b) * TCGen.eval a b TCGen.a = (c5509 a b) := tc_cong a b (p38431 a b) (p30034 a b) rfl
theorem p38433 : (c5509 a b) * TCGen.eval a b TCGen.A = (c5928 a b) := tc_inv a b (p38432 a b)
theorem p38434 : (c5928 a b) = (c6913 a b) := tc_sym (p38411 a b)
theorem p38435 : (c5929 a b) = (c5472 a b) := tc_col a b (p38434 a b) (p23827 a b) (p27737 a b)
theorem p38436 : (c5472 a b) = (c5929 a b) := tc_sym (p38435 a b)
theorem p38437 : (c5929 a b) = (c5472 a b) := tc_sym (p38436 a b)
theorem p38438 : (c5928 a b) = (c6913 a b) := tc_sym (p38411 a b)
theorem p38439 : (c5928 a b) * TCGen.eval a b TCGen.b = (c6926 a b) := tc_cong a b (p38438 a b) (p27770 a b) rfl
theorem p38440 : (c6926 a b) * TCGen.eval a b TCGen.B = (c5928 a b) := tc_inv a b (p38439 a b)
theorem p38441 : (c2020 a b) = (c6876 a b) := tc_sym (p38417 a b)
theorem p38442 : (c6902 a b) = (c6875 a b) := tc_col a b (p38441 a b) (p31373 a b) (p27609 a b)
theorem p38443 : (c6875 a b) = (c6902 a b) := tc_sym (p38442 a b)
theorem p38444 : (c6902 a b) = (c6875 a b) := tc_sym (p38443 a b)
theorem p38445 : (c4147 a b) = (c6864 a b) := tc_sym (p38423 a b)
theorem p38446 : (c782 a b) = (c7719 a b) := tc_col a b (p38445 a b) (p14207 a b) (p34139 a b)
theorem p38447 : (c7719 a b) = (c782 a b) := tc_sym (p38446 a b)
theorem p38448 : (c4147 a b) = (c6864 a b) := tc_sym (p38423 a b)
theorem p38449 : (c4206 a b) = (c4132 a b) := tc_col a b (p38448 a b) (p14405 a b) (p31313 a b)
theorem p38450 : (c4132 a b) = (c4206 a b) := tc_sym (p38449 a b)
theorem p38451 : (c4206 a b) = (c4132 a b) := tc_sym (p38450 a b)
theorem p38452 : (c4147 a b) = (c6864 a b) := tc_sym (p38423 a b)
theorem p38453 : (c4224 a b) = (c6935 a b) := tc_col a b (p38452 a b) (p14450 a b) (p27801 a b)
theorem p38454 : (c6935 a b) = (c4224 a b) := tc_sym (p38453 a b)
theorem p38455 : (c6824 a b) = (c6911 a b) := tc_sym (p38427 a b)
theorem p38456 : (c6824 a b) * TCGen.eval a b TCGen.A = (c5733 a b) := tc_cong a b (p38455 a b) (p27696 a b) rfl
theorem p38458 : (c5472 a b) = (c5929 a b) := tc_sym (p38437 a b)
theorem p38459 : (c5472 a b) * TCGen.eval a b TCGen.a = (c5928 a b) := tc_cong a b (p38458 a b) (p23828 a b) rfl
theorem p38460 : (c5928 a b) * TCGen.eval a b TCGen.A = (c5472 a b) := tc_inv a b (p38459 a b)
theorem p38461 : (c5472 a b) = (c5929 a b) := tc_sym (p38437 a b)
theorem p38462 : (c1141 a b) = (c5930 a b) := tc_col a b (p38461 a b) (p21214 a b) (p23829 a b)
theorem p38463 : (c5930 a b) = (c1141 a b) := tc_sym (p38462 a b)
theorem p38464 : (c6875 a b) = (c6902 a b) := tc_sym (p38444 a b)
theorem p38465 : (c6874 a b) = (c6901 a b) := tc_col a b (p38464 a b) (p27607 a b) (p27672 a b)
theorem p38466 : (c6901 a b) = (c6874 a b) := tc_sym (p38465 a b)
theorem p38467 : (c6875 a b) = (c6902 a b) := tc_sym (p38444 a b)
theorem p38468 : (c6875 a b) * TCGen.eval a b TCGen.b = (c2020 a b) := tc_cong a b (p38467 a b) (p31374 a b) rfl
theorem p38469 : (c2020 a b) * TCGen.eval a b TCGen.B = (c6875 a b) := tc_inv a b (p38468 a b)
theorem p38470 : (c782 a b) = (c7719 a b) := tc_sym (p38447 a b)
theorem p38471 : (c773 a b) = (c7720 a b) := tc_col a b (p38470 a b) (p14316 a b) (p34141 a b)
theorem p38472 : (c7720 a b) = (c773 a b) := tc_sym (p38471 a b)
theorem p38473 : (c4132 a b) = (c4206 a b) := tc_sym (p38451 a b)
theorem p38474 : (c4132 a b) * TCGen.eval a b TCGen.a = (c4147 a b) := tc_cong a b (p38473 a b) (p14406 a b) rfl
theorem p38475 : (c4147 a b) * TCGen.eval a b TCGen.A = (c4132 a b) := tc_inv a b (p38474 a b)
theorem p38476 : (c4132 a b) = (c4206 a b) := tc_sym (p38451 a b)
theorem p38477 : (c1440 a b) = (c5380 a b) := tc_col a b (p38476 a b) (p34265 a b) (p20664 a b)
theorem p38478 : (c5380 a b) = (c1440 a b) := tc_sym (p38477 a b)
theorem p38479 : (c4132 a b) = (c4206 a b) := tc_sym (p38451 a b)
theorem p38480 : (c4132 a b) * TCGen.eval a b TCGen.B = (c7911 a b) := tc_cong a b (p38479 a b) (p37905 a b) rfl
theorem p38481 : (c7911 a b) * TCGen.eval a b TCGen.b = (c4132 a b) := tc_inv a b (p38480 a b)
theorem p38482 : (c4224 a b) = (c6935 a b) := tc_sym (p38454 a b)
theorem p38483 : (c4499 a b) = (c6934 a b) := tc_col a b (p38482 a b) (p29268 a b) (p27799 a b)
theorem p38484 : (c6934 a b) = (c4499 a b) := tc_sym (p38483 a b)
theorem p38485 : (c1141 a b) = (c5930 a b) := tc_sym (p38463 a b)
theorem p38486 : (c1142 a b) = (c5931 a b) := tc_col a b (p38485 a b) (p3374 a b) (p23831 a b)
theorem p38487 : (c5931 a b) = (c1142 a b) := tc_sym (p38486 a b)
theorem p38488 : (c6874 a b) = (c6901 a b) := tc_sym (p38466 a b)
theorem p38489 : (c6874 a b) * TCGen.eval a b TCGen.B = (c6900 a b) := tc_cong a b (p38488 a b) (p27670 a b) rfl
theorem p38490 : (c6900 a b) * TCGen.eval a b TCGen.b = (c6874 a b) := tc_inv a b (p38489 a b)
theorem p38491 : (c773 a b) = (c7720 a b) := tc_sym (p38472 a b)
theorem p38492 : (c772 a b) = (c7721 a b) := tc_col a b (p38491 a b) (p2280 a b) (p34143 a b)
theorem p38493 : (c7721 a b) = (c772 a b) := tc_sym (p38492 a b)
theorem p38494 : (c1440 a b) = (c5380 a b) := tc_sym (p38478 a b)
theorem p38495 : (c1440 a b) * TCGen.eval a b TCGen.A = (c5379 a b) := tc_cong a b (p38494 a b) (p20662 a b) rfl
theorem p38496 : (c5379 a b) * TCGen.eval a b TCGen.a = (c1440 a b) := tc_inv a b (p38495 a b)
theorem p38497 : (c1440 a b) = (c5380 a b) := tc_sym (p38478 a b)
theorem p38498 : (c1439 a b) = (c7910 a b) := tc_col a b (p38497 a b) (p4319 a b) (p37910 a b)
theorem p38499 : (c7910 a b) = (c1439 a b) := tc_sym (p38498 a b)
theorem p38500 : (c4499 a b) = (c6934 a b) := tc_sym (p38484 a b)
theorem p38501 : (c4435 a b) = (c6933 a b) := tc_col a b (p38500 a b) (p35860 a b) (p27797 a b)
theorem p38502 : (c6933 a b) = (c4435 a b) := tc_sym (p38501 a b)
theorem p38503 : (c1142 a b) = (c5931 a b) := tc_sym (p38487 a b)
theorem p38504 : (c6931 a b) = (c6002 a b) := tc_col a b (p38503 a b) (p27790 a b) (p32964 a b)
theorem p38505 : (c6002 a b) = (c6931 a b) := tc_sym (p38504 a b)
theorem p38506 : (c6931 a b) = (c6002 a b) := tc_sym (p38505 a b)
theorem p38507 : (c1142 a b) = (c5931 a b) := tc_sym (p38487 a b)
theorem p38508 : (c1143 a b) = (c2364 a b) := tc_col a b (p38507 a b) (p3376 a b) (p23833 a b)
theorem p38509 : (c2364 a b) = (c1143 a b) := tc_sym (p38508 a b)
theorem p38510 : (c772 a b) = (c7721 a b) := tc_sym (p38493 a b)
theorem p38511 : (c3631 a b) = (c7722 a b) := tc_col a b (p38510 a b) (p34059 a b) (p34145 a b)
theorem p38512 : (c7722 a b) = (c3631 a b) := tc_sym (p38511 a b)
theorem p38513 : (c1439 a b) = (c7910 a b) := tc_sym (p38499 a b)
theorem p38514 : (c1438 a b) = (c7869 a b) := tc_col a b (p38513 a b) (p4317 a b) (p37901 a b)
theorem p38515 : (c7869 a b) = (c1438 a b) := tc_sym (p38514 a b)
theorem p38516 : (c1439 a b) = (c7910 a b) := tc_sym (p38499 a b)
theorem p38517 : (c7483 a b) = (c7911 a b) := tc_col a b (p38516 a b) (p33287 a b) (p37902 a b)
theorem p38518 : (c7911 a b) = (c7483 a b) := tc_sym (p38517 a b)
theorem p38519 : (c4435 a b) = (c6933 a b) := tc_sym (p38502 a b)
theorem p38520 : (c6104 a b) = (c6932 a b) := tc_col a b (p38519 a b) (p35734 a b) (p27795 a b)
theorem p38521 : (c6932 a b) = (c6104 a b) := tc_sym (p38520 a b)
theorem p38522 : (c6002 a b) = (c6931 a b) := tc_sym (p38506 a b)
theorem p38523 : (c6002 a b) * TCGen.eval a b TCGen.A = (c1142 a b) := tc_cong a b (p38522 a b) (p27791 a b) rfl
theorem p38524 : (c1142 a b) * TCGen.eval a b TCGen.a = (c6002 a b) := tc_inv a b (p38523 a b)
theorem p38525 : (c6002 a b) = (c6931 a b) := tc_sym (p38506 a b)
theorem p38526 : (c6002 a b) * TCGen.eval a b TCGen.b = (c6104 a b) := tc_cong a b (p38525 a b) (p27792 a b) (p38521 a b)
theorem p38528 : (c6002 a b) = (c6931 a b) := tc_sym (p38506 a b)
theorem p38529 : (c4436 a b) = (c6936 a b) := tc_col a b (p38528 a b) (p34374 a b) (p27802 a b)
theorem p38530 : (c6936 a b) = (c4436 a b) := tc_sym (p38529 a b)
theorem p38531 : (c1143 a b) = (c2364 a b) := tc_sym (p38509 a b)
theorem p38532 : (c1143 a b) * TCGen.eval a b TCGen.a = (c2347 a b) := tc_cong a b (p38531 a b) (p29070 a b) rfl
theorem p38533 : (c2347 a b) * TCGen.eval a b TCGen.A = (c1143 a b) := tc_inv a b (p38532 a b)
theorem p38534 : (c1143 a b) = (c2364 a b) := tc_sym (p38509 a b)
theorem p38535 : (c1144 a b) = (c1088 a b) := tc_col a b (p38534 a b) (p3378 a b) (p18082 a b)
theorem p38536 : (c1088 a b) = (c1144 a b) := tc_sym (p38535 a b)
theorem p38537 : (c1144 a b) = (c1088 a b) := tc_sym (p38536 a b)
theorem p38538 : (c1143 a b) = (c2364 a b) := tc_sym (p38509 a b)
theorem p38539 : (c6965 a b) = (c2365 a b) := tc_col a b (p38538 a b) (p27876 a b) (p7594 a b)
theorem p38540 : (c2365 a b) = (c6965 a b) := tc_sym (p38539 a b)
theorem p38541 : (c6965 a b) = (c2365 a b) := tc_sym (p38540 a b)
theorem p38542 : (c3631 a b) = (c7722 a b) := tc_sym (p38512 a b)
theorem p38543 : (c7322 a b) = (c7593 a b) := tc_col a b (p38542 a b) (p32087 a b) (p34147 a b)
theorem p38544 : (c7593 a b) = (c7322 a b) := tc_sym (p38543 a b)
theorem p38545 : (c1438 a b) = (c7869 a b) := tc_sym (p38515 a b)
theorem p38546 : (c7424 a b) = (c7831 a b) := tc_col a b (p38545 a b) (p32899 a b) (p37689 a b)
theorem p38547 : (c7831 a b) = (c7424 a b) := tc_sym (p38546 a b)
theorem p38548 : (c1438 a b) = (c7869 a b) := tc_sym (p38515 a b)
theorem p38549 : (c1438 a b) * TCGen.eval a b TCGen.b = (c7870 a b) := tc_cong a b (p38548 a b) (p37690 a b) rfl
theorem p38550 : (c7870 a b) * TCGen.eval a b TCGen.B = (c1438 a b) := tc_inv a b (p38549 a b)
theorem p38551 : (c1438 a b) = (c7869 a b) := tc_sym (p38515 a b)
theorem p38552 : (c1437 a b) = (c7872 a b) := tc_col a b (p38551 a b) (p4315 a b) (p37696 a b)
theorem p38553 : (c7872 a b) = (c1437 a b) := tc_sym (p38552 a b)
theorem p38554 : (c7483 a b) = (c7911 a b) := tc_sym (p38518 a b)
theorem p38555 : (c7638 a b) = (c4132 a b) := tc_col a b (p38554 a b) (p33614 a b) (p38481 a b)
theorem p38556 : (c4132 a b) = (c7638 a b) := tc_sym (p38555 a b)
theorem p38557 : (c7638 a b) = (c4132 a b) := tc_sym (p38556 a b)
theorem p38558 : (c4436 a b) = (c6936 a b) := tc_sym (p38530 a b)
theorem p38559 : (c4435 a b) = (c6937 a b) := tc_col a b (p38558 a b) (p15137 a b) (p27804 a b)
theorem p38560 : (c6937 a b) = (c4435 a b) := tc_sym (p38559 a b)
theorem p38561 : (c1088 a b) = (c1144 a b) := tc_sym (p38537 a b)
theorem p38562 : (c1088 a b) * TCGen.eval a b TCGen.a = (c1143 a b) := tc_cong a b (p38561 a b) (p3379 a b) rfl
theorem p38563 : (c1143 a b) * TCGen.eval a b TCGen.A = (c1088 a b) := tc_inv a b (p38562 a b)
theorem p38564 : (c1088 a b) = (c1144 a b) := tc_sym (p38537 a b)
theorem p38565 : (c1087 a b) = (c1145 a b) := tc_col a b (p38564 a b) (p3215 a b) (p3380 a b)
theorem p38566 : (c1145 a b) = (c1087 a b) := tc_sym (p38565 a b)
theorem p38567 : (c2365 a b) = (c6965 a b) := tc_sym (p38541 a b)
theorem p38568 : (c1823 a b) = (c6966 a b) := tc_col a b (p38567 a b) (p35580 a b) (p27878 a b)
theorem p38569 : (c6966 a b) = (c1823 a b) := tc_sym (p38568 a b)
theorem p38570 : (c2365 a b) = (c6965 a b) := tc_sym (p38541 a b)
theorem p38571 : (c2365 a b) * TCGen.eval a b TCGen.B = (c1143 a b) := tc_cong a b (p38570 a b) (p27877 a b) rfl
theorem p38572 : (c1143 a b) * TCGen.eval a b TCGen.b = (c2365 a b) := tc_inv a b (p38571 a b)
theorem p38573 : (c7322 a b) = (c7593 a b) := tc_sym (p38544 a b)
theorem p38574 : (c7322 a b) * TCGen.eval a b TCGen.b = (c4461 a b) := tc_cong a b (p38573 a b) (p35493 a b) rfl
theorem p38575 : (c4461 a b) * TCGen.eval a b TCGen.B = (c7322 a b) := tc_inv a b (p38574 a b)
theorem p38576 : (c7322 a b) = (c7593 a b) := tc_sym (p38544 a b)
theorem p38577 : (c7323 a b) = (c7594 a b) := tc_col a b (p38576 a b) (p31914 a b) (p33499 a b)
theorem p38578 : (c7594 a b) = (c7323 a b) := tc_sym (p38577 a b)
theorem p38579 : (c7424 a b) = (c7831 a b) := tc_sym (p38547 a b)
theorem p38580 : (c7424 a b) * TCGen.eval a b TCGen.A = (c7868 a b) := tc_cong a b (p38579 a b) (p37660 a b) rfl
theorem p38581 : (c7868 a b) * TCGen.eval a b TCGen.a = (c7424 a b) := tc_inv a b (p38580 a b)
theorem p38582 : (c7424 a b) = (c7831 a b) := tc_sym (p38547 a b)
theorem p38583 : (c7425 a b) = (c3972 a b) := tc_col a b (p38582 a b) (p32901 a b) (p37491 a b)
theorem p38584 : (c3972 a b) = (c7425 a b) := tc_sym (p38583 a b)
theorem p38585 : (c7425 a b) = (c3972 a b) := tc_sym (p38584 a b)
theorem p38586 : (c7424 a b) = (c7831 a b) := tc_sym (p38547 a b)
theorem p38587 : (c7424 a b) * TCGen.eval a b TCGen.B = (c4894 a b) := tc_cong a b (p38586 a b) (p37671 a b) rfl
theorem p38588 : (c4894 a b) * TCGen.eval a b TCGen.b = (c7424 a b) := tc_inv a b (p38587 a b)
theorem p38589 : (c1437 a b) = (c7872 a b) := tc_sym (p38553 a b)
theorem p38590 : (c1437 a b) * TCGen.eval a b TCGen.B = (c7873 a b) := tc_cong a b (p38589 a b) (p37698 a b) rfl
theorem p38591 : (c7873 a b) * TCGen.eval a b TCGen.b = (c1437 a b) := tc_inv a b (p38590 a b)
theorem p38592 : (c4132 a b) = (c7638 a b) := tc_sym (p38557 a b)
theorem p38593 : (c4147 a b) = (c7637 a b) := tc_col a b (p38592 a b) (p38474 a b) (p33612 a b)
theorem p38594 : (c7637 a b) = (c4147 a b) := tc_sym (p38593 a b)
theorem p38595 : (c4132 a b) = (c7638 a b) := tc_sym (p38557 a b)
theorem p38596 : (c4132 a b) * TCGen.eval a b TCGen.B = (c7483 a b) := tc_cong a b (p38595 a b) (p33613 a b) rfl
theorem p38597 : (c7483 a b) * TCGen.eval a b TCGen.b = (c4132 a b) := tc_inv a b (p38596 a b)
theorem p38598 : (c4435 a b) = (c6937 a b) := tc_sym (p38560 a b)
theorem p38599 : (c4499 a b) = (c6938 a b) := tc_col a b (p38598 a b) (p35861 a b) (p27806 a b)
theorem p38600 : (c6938 a b) = (c4499 a b) := tc_sym (p38599 a b)
theorem p38601 : (c1087 a b) = (c1145 a b) := tc_sym (p38566 a b)
theorem p38602 : (c1189 a b) = (c1146 a b) := tc_col a b (p38601 a b) (p18018 a b) (p3382 a b)
theorem p38603 : (c1146 a b) = (c1189 a b) := tc_sym (p38602 a b)
theorem p38604 : (c1189 a b) = (c1146 a b) := tc_sym (p38603 a b)
theorem p38605 : (c1823 a b) = (c6966 a b) := tc_sym (p38569 a b)
theorem p38606 : (c1656 a b) = (c6967 a b) := tc_col a b (p38605 a b) (p20435 a b) (p27880 a b)
theorem p38607 : (c6967 a b) = (c1656 a b) := tc_sym (p38606 a b)
theorem p38608 : (c1823 a b) = (c6966 a b) := tc_sym (p38569 a b)
theorem p38609 : (c7338 a b) = (c7065 a b) := tc_col a b (p38608 a b) (p35950 a b) (p28203 a b)
theorem p38610 : (c7065 a b) = (c7338 a b) := tc_sym (p38609 a b)
theorem p38611 : (c7338 a b) = (c7065 a b) := tc_sym (p38610 a b)
theorem p38612 : (c7323 a b) = (c7594 a b) := tc_sym (p38578 a b)
theorem p38613 : (c7324 a b) = (c7583 a b) := tc_col a b (p38612 a b) (p31916 a b) (p33501 a b)
theorem p38614 : (c7583 a b) = (c7324 a b) := tc_sym (p38613 a b)
theorem p38615 : (c3972 a b) = (c7425 a b) := tc_sym (p38585 a b)
theorem p38616 : (c4003 a b) = (c7426 a b) := tc_col a b (p38615 a b) (p13595 a b) (p32903 a b)
theorem p38617 : (c7426 a b) = (c4003 a b) := tc_sym (p38616 a b)
theorem p38618 : (c3972 a b) = (c7425 a b) := tc_sym (p38585 a b)
theorem p38619 : (c3972 a b) * TCGen.eval a b TCGen.B = (c7424 a b) := tc_cong a b (p38618 a b) (p32902 a b) rfl
theorem p38620 : (c7424 a b) * TCGen.eval a b TCGen.b = (c3972 a b) := tc_inv a b (p38619 a b)
theorem p38621 : (c4147 a b) = (c7637 a b) := tc_sym (p38594 a b)
theorem p38622 : (c4224 a b) = (c7636 a b) := tc_col a b (p38621 a b) (p14450 a b) (p33610 a b)
theorem p38623 : (c7636 a b) = (c4224 a b) := tc_sym (p38622 a b)
theorem p38624 : (c4499 a b) = (c6938 a b) := tc_sym (p38600 a b)
theorem p38625 : (c4224 a b) = (c6939 a b) := tc_col a b (p38624 a b) (p29267 a b) (p27808 a b)
theorem p38626 : (c6939 a b) = (c4224 a b) := tc_sym (p38625 a b)
theorem p38627 : (c1146 a b) = (c1189 a b) := tc_sym (p38604 a b)
theorem p38628 : (c1146 a b) * TCGen.eval a b TCGen.a = (c2021 a b) := tc_cong a b (p38627 a b) (p7048 a b) rfl
theorem p38629 : (c2021 a b) * TCGen.eval a b TCGen.A = (c1146 a b) := tc_inv a b (p38628 a b)
theorem p38630 : (c1146 a b) = (c1189 a b) := tc_sym (p38604 a b)
theorem p38631 : (c1146 a b) * TCGen.eval a b TCGen.A = (c1087 a b) := tc_cong a b (p38630 a b) (p18019 a b) rfl
theorem p38632 : (c1087 a b) * TCGen.eval a b TCGen.a = (c1146 a b) := tc_inv a b (p38631 a b)
theorem p38633 : (c1146 a b) = (c1189 a b) := tc_sym (p38604 a b)
theorem p38634 : (c1147 a b) = (c2128 a b) := tc_col a b (p38633 a b) (p3384 a b) (p7051 a b)
theorem p38635 : (c2128 a b) = (c1147 a b) := tc_sym (p38634 a b)
theorem p38636 : (c1146 a b) = (c1189 a b) := tc_sym (p38604 a b)
theorem p38637 : (c1146 a b) * TCGen.eval a b TCGen.B = (c490 a b) := tc_cong a b (p38636 a b) (p3493 a b) rfl
theorem p38638 : (c490 a b) * TCGen.eval a b TCGen.b = (c1146 a b) := tc_inv a b (p38637 a b)
theorem p38639 : (c1656 a b) = (c6967 a b) := tc_sym (p38607 a b)
theorem p38640 : (c1655 a b) = (c7087 a b) := tc_col a b (p38639 a b) (p5139 a b) (p28261 a b)
theorem p38641 : (c7087 a b) = (c1655 a b) := tc_sym (p38640 a b)
theorem p38642 : (c1656 a b) = (c6967 a b) := tc_sym (p38607 a b)
theorem p38643 : (c1761 a b) = (c7050 a b) := tc_col a b (p38642 a b) (p20431 a b) (p28167 a b)
theorem p38644 : (c7050 a b) = (c1761 a b) := tc_sym (p38643 a b)
theorem p38645 : (c1656 a b) = (c6967 a b) := tc_sym (p38607 a b)
theorem p38646 : (c5663 a b) = (c6915 a b) := tc_col a b (p38645 a b) (p22069 a b) (p27882 a b)
theorem p38647 : (c6915 a b) = (c5663 a b) := tc_sym (p38646 a b)
theorem p38648 : (c7065 a b) = (c7338 a b) := tc_sym (p38611 a b)
theorem p38649 : (c7065 a b) * TCGen.eval a b TCGen.a = (c7337 a b) := tc_cong a b (p38648 a b) (p32159 a b) rfl
theorem p38651 : (c7065 a b) = (c7338 a b) := tc_sym (p38611 a b)
theorem p38652 : (c7065 a b) * TCGen.eval a b TCGen.b = (c1823 a b) := tc_cong a b (p38651 a b) (p35951 a b) rfl
theorem p38653 : (c1823 a b) * TCGen.eval a b TCGen.B = (c7065 a b) := tc_inv a b (p38652 a b)
theorem p38654 : (c7324 a b) = (c7583 a b) := tc_sym (p38614 a b)
theorem p38655 : (c7324 a b) * TCGen.eval a b TCGen.B = (c3613 a b) := tc_cong a b (p38654 a b) (p36436 a b) rfl
theorem p38656 : (c3613 a b) * TCGen.eval a b TCGen.b = (c7324 a b) := tc_inv a b (p38655 a b)
theorem p38657 : (c4003 a b) = (c7426 a b) := tc_sym (p38617 a b)
theorem p38658 : (c7824 a b) = (c5342 a b) := tc_col a b (p38657 a b) (p37470 a b) (p32905 a b)
theorem p38659 : (c5342 a b) = (c7824 a b) := tc_sym (p38658 a b)
theorem p38660 : (c7824 a b) = (c5342 a b) := tc_sym (p38659 a b)
theorem p38661 : (c4224 a b) = (c7636 a b) := tc_sym (p38623 a b)
theorem p38662 : (c4499 a b) = (c7635 a b) := tc_col a b (p38661 a b) (p29268 a b) (p33608 a b)
theorem p38663 : (c7635 a b) = (c4499 a b) := tc_sym (p38662 a b)
theorem p38664 : (c4224 a b) = (c6939 a b) := tc_sym (p38626 a b)
theorem p38665 : (c6184 a b) = (c6940 a b) := tc_col a b (p38664 a b) (p36016 a b) (p27810 a b)
theorem p38666 : (c6940 a b) = (c6184 a b) := tc_sym (p38665 a b)
theorem p38667 : (c1147 a b) = (c2128 a b) := tc_sym (p38635 a b)
theorem p38668 : (c1147 a b) * TCGen.eval a b TCGen.a = (c2328 a b) := tc_cong a b (p38667 a b) (p7496 a b) rfl
theorem p38669 : (c2328 a b) * TCGen.eval a b TCGen.A = (c1147 a b) := tc_inv a b (p38668 a b)
theorem p38670 : (c1147 a b) = (c2128 a b) := tc_sym (p38635 a b)
theorem p38671 : (c1148 a b) = (c2127 a b) := tc_col a b (p38670 a b) (p3386 a b) (p6704 a b)
theorem p38672 : (c2127 a b) = (c1148 a b) := tc_sym (p38671 a b)
theorem p38673 : (c1147 a b) = (c2128 a b) := tc_sym (p38635 a b)
theorem p38674 : (c1147 a b) * TCGen.eval a b TCGen.b = (c2246 a b) := tc_cong a b (p38673 a b) (p7468 a b) rfl
theorem p38675 : (c2246 a b) * TCGen.eval a b TCGen.B = (c1147 a b) := tc_inv a b (p38674 a b)
theorem p38676 : (c1655 a b) = (c7087 a b) := tc_sym (p38641 a b)
theorem p38677 : (c1086 a b) = (c7088 a b) := tc_col a b (p38676 a b) (p18048 a b) (p28263 a b)
theorem p38678 : (c7088 a b) = (c1086 a b) := tc_sym (p38677 a b)
theorem p38679 : (c1761 a b) = (c7050 a b) := tc_sym (p38644 a b)
theorem p38680 : (c1934 a b) = (c7049 a b) := tc_col a b (p38679 a b) (p6026 a b) (p28165 a b)
theorem p38681 : (c7049 a b) = (c1934 a b) := tc_sym (p38680 a b)
theorem p38682 : (c5663 a b) = (c6915 a b) := tc_sym (p38647 a b)
theorem p38683 : (c5664 a b) = (c5468 a b) := tc_col a b (p38682 a b) (p22071 a b) (p27711 a b)
theorem p38684 : (c5468 a b) = (c5664 a b) := tc_sym (p38683 a b)
theorem p38685 : (c5664 a b) = (c5468 a b) := tc_sym (p38684 a b)
theorem p38686 : (c5663 a b) = (c6915 a b) := tc_sym (p38647 a b)
theorem p38687 : (c5663 a b) * TCGen.eval a b TCGen.A = (c3565 a b) := tc_cong a b (p38686 a b) (p30701 a b) rfl
theorem p38688 : (c3565 a b) * TCGen.eval a b TCGen.a = (c5663 a b) := tc_inv a b (p38687 a b)
theorem p38689 : (c5663 a b) = (c6915 a b) := tc_sym (p38647 a b)
theorem p38690 : (c5663 a b) * TCGen.eval a b TCGen.b = (c6971 a b) := tc_cong a b (p38689 a b) (p27893 a b) rfl
theorem p38691 : (c6971 a b) * TCGen.eval a b TCGen.B = (c5663 a b) := tc_inv a b (p38690 a b)
theorem p38692 : (c5342 a b) = (c7824 a b) := tc_sym (p38660 a b)
theorem p38693 : (c5342 a b) * TCGen.eval a b TCGen.a = (c7825 a b) := tc_cong a b (p38692 a b) (p37472 a b) rfl
theorem p38694 : (c7825 a b) * TCGen.eval a b TCGen.A = (c5342 a b) := tc_inv a b (p38693 a b)
theorem p38695 : (c5342 a b) = (c7824 a b) := tc_sym (p38660 a b)
theorem p38696 : (c5343 a b) = (c7903 a b) := tc_col a b (p38695 a b) (p20482 a b) (p37776 a b)
theorem p38697 : (c7903 a b) = (c5343 a b) := tc_sym (p38696 a b)
theorem p38698 : (c5342 a b) = (c7824 a b) := tc_sym (p38660 a b)
theorem p38699 : (c5342 a b) * TCGen.eval a b TCGen.B = (c4003 a b) := tc_cong a b (p38698 a b) (p37471 a b) rfl
theorem p38700 : (c4003 a b) * TCGen.eval a b TCGen.b = (c5342 a b) := tc_inv a b (p38699 a b)
theorem p38701 : (c4499 a b) = (c7635 a b) := tc_sym (p38663 a b)
theorem p38702 : (c4500 a b) = (c7567 a b) := tc_col a b (p38701 a b) (p15324 a b) (p37967 a b)
theorem p38703 : (c7567 a b) = (c4500 a b) := tc_sym (p38702 a b)
theorem p38704 : (c6184 a b) = (c6940 a b) := tc_sym (p38666 a b)
theorem p38705 : (c6184 a b) * TCGen.eval a b TCGen.B = (c4204 a b) := tc_cong a b (p38704 a b) (p38420 a b) rfl
theorem p38706 : (c4204 a b) * TCGen.eval a b TCGen.b = (c6184 a b) := tc_inv a b (p38705 a b)
theorem p38707 : (c1148 a b) = (c2127 a b) := tc_sym (p38672 a b)
theorem p38708 : (c4466 a b) = (c7935 a b) := tc_col a b (p38707 a b) (p35948 a b) (p38315 a b)
theorem p38709 : (c7935 a b) = (c4466 a b) := tc_sym (p38708 a b)
theorem p38710 : (c1148 a b) = (c2127 a b) := tc_sym (p38672 a b)
theorem p38711 : (c1149 a b) = (c2126 a b) := tc_col a b (p38710 a b) (p3388 a b) (p6702 a b)
theorem p38712 : (c2126 a b) = (c1149 a b) := tc_sym (p38711 a b)
theorem p38713 : (c1086 a b) = (c7088 a b) := tc_sym (p38678 a b)
theorem p38714 : (c2021 a b) = (c7089 a b) := tc_col a b (p38713 a b) (p18040 a b) (p28265 a b)
theorem p38715 : (c7089 a b) = (c2021 a b) := tc_sym (p38714 a b)
theorem p38716 : (c1934 a b) = (c7049 a b) := tc_sym (p38681 a b)
theorem p38717 : (c1934 a b) * TCGen.eval a b TCGen.A = (c7048 a b) := tc_cong a b (p38716 a b) (p28163 a b) rfl
theorem p38718 : (c7048 a b) * TCGen.eval a b TCGen.a = (c1934 a b) := tc_inv a b (p38717 a b)
theorem p38719 : (c5468 a b) = (c5664 a b) := tc_sym (p38685 a b)
theorem p38720 : (c5468 a b) * TCGen.eval a b TCGen.A = (c5663 a b) := tc_cong a b (p38719 a b) (p22072 a b) rfl
theorem p38721 : (c5663 a b) * TCGen.eval a b TCGen.a = (c5468 a b) := tc_inv a b (p38720 a b)
theorem p38722 : (c5468 a b) = (c5664 a b) := tc_sym (p38685 a b)
theorem p38723 : (c5469 a b) = (c5665 a b) := tc_col a b (p38722 a b) (p21206 a b) (p22073 a b)
theorem p38724 : (c5665 a b) = (c5469 a b) := tc_sym (p38723 a b)
theorem p38725 : (c5343 a b) = (c7903 a b) := tc_sym (p38697 a b)
theorem p38726 : (c5343 a b) * TCGen.eval a b TCGen.b = (c7904 a b) := tc_cong a b (p38725 a b) (p37778 a b) rfl
theorem p38727 : (c7904 a b) * TCGen.eval a b TCGen.B = (c5343 a b) := tc_inv a b (p38726 a b)
theorem p38728 : (c4500 a b) = (c7567 a b) := tc_sym (p38703 a b)
theorem p38729 : (c4614 a b) = (c5358 a b) := tc_col a b (p38728 a b) (p15925 a b) (p34696 a b)
theorem p38730 : (c5358 a b) = (c4614 a b) := tc_sym (p38729 a b)
theorem p38731 : (c4500 a b) = (c7567 a b) := tc_sym (p38703 a b)
theorem p38732 : (c4635 a b) = (c7566 a b) := tc_col a b (p38731 a b) (p16019 a b) (p33379 a b)
theorem p38733 : (c7566 a b) = (c4635 a b) := tc_sym (p38732 a b)
theorem p38734 : (c4466 a b) = (c7935 a b) := tc_sym (p38709 a b)
theorem p38735 : (c7663 a b) = (c7936 a b) := tc_col a b (p38734 a b) (p35941 a b) (p38317 a b)
theorem p38736 : (c7936 a b) = (c7663 a b) := tc_sym (p38735 a b)
theorem p38737 : (c1149 a b) = (c2126 a b) := tc_sym (p38712 a b)
theorem p38738 : (c4389 a b) = (c2125 a b) := tc_col a b (p38737 a b) (p20571 a b) (p6700 a b)
theorem p38739 : (c2125 a b) = (c4389 a b) := tc_sym (p38738 a b)
theorem p38740 : (c4389 a b) = (c2125 a b) := tc_sym (p38739 a b)
theorem p38741 : (c2021 a b) = (c7089 a b) := tc_sym (p38715 a b)
theorem p38742 : (c2150 a b) = (c7090 a b) := tc_col a b (p38741 a b) (p6756 a b) (p28267 a b)
theorem p38743 : (c7090 a b) = (c2150 a b) := tc_sym (p38742 a b)
theorem p38744 : (c5469 a b) = (c5665 a b) := tc_sym (p38724 a b)
theorem p38745 : (c6910 a b) = (c5666 a b) := tc_col a b (p38744 a b) (p27719 a b) (p22075 a b)
theorem p38746 : (c5666 a b) = (c6910 a b) := tc_sym (p38745 a b)
theorem p38747 : (c6910 a b) = (c5666 a b) := tc_sym (p38746 a b)
theorem p38748 : (c4614 a b) = (c5358 a b) := tc_sym (p38730 a b)
theorem p38749 : (c4615 a b) = (c1804 a b) := tc_col a b (p38748 a b) (p15927 a b) (p20588 a b)
theorem p38750 : (c1804 a b) = (c4615 a b) := tc_sym (p38749 a b)
theorem p38751 : (c4615 a b) = (c1804 a b) := tc_sym (p38750 a b)
theorem p38752 : (c4614 a b) = (c5358 a b) := tc_sym (p38730 a b)
theorem p38753 : (c4633 a b) = (c5357 a b) := tc_col a b (p38752 a b) (p16013 a b) (p20587 a b)
theorem p38754 : (c5357 a b) = (c4633 a b) := tc_sym (p38753 a b)
theorem p38755 : (c4614 a b) = (c5358 a b) := tc_sym (p38730 a b)
theorem p38756 : (c4614 a b) * TCGen.eval a b TCGen.B = (c7632 a b) := tc_cong a b (p38755 a b) (p37963 a b) rfl
theorem p38757 : (c7632 a b) * TCGen.eval a b TCGen.b = (c4614 a b) := tc_inv a b (p38756 a b)
theorem p38758 : (c4635 a b) = (c7566 a b) := tc_sym (p38733 a b)
theorem p38759 : (c1187 a b) = (c7565 a b) := tc_col a b (p38758 a b) (p16023 a b) (p33377 a b)
theorem p38760 : (c7565 a b) = (c1187 a b) := tc_sym (p38759 a b)
theorem p38761 : (c7663 a b) = (c7936 a b) := tc_sym (p38736 a b)
theorem p38762 : (c7663 a b) * TCGen.eval a b TCGen.b = (c7355 a b) := tc_cong a b (p38761 a b) (p38319 a b) rfl
theorem p38763 : (c7355 a b) * TCGen.eval a b TCGen.B = (c7663 a b) := tc_inv a b (p38762 a b)
theorem p38764 : (c2125 a b) = (c4389 a b) := tc_sym (p38740 a b)
theorem p38765 : (c2125 a b) * TCGen.eval a b TCGen.a = (c1149 a b) := tc_cong a b (p38764 a b) (p20570 a b) rfl
theorem p38766 : (c1149 a b) * TCGen.eval a b TCGen.A = (c2125 a b) := tc_inv a b (p38765 a b)
theorem p38767 : (c2125 a b) = (c4389 a b) := tc_sym (p38740 a b)
theorem p38768 : (c2125 a b) * TCGen.eval a b TCGen.A = (c1071 a b) := tc_cong a b (p38767 a b) (p15017 a b) rfl
theorem p38769 : (c1071 a b) * TCGen.eval a b TCGen.a = (c2125 a b) := tc_inv a b (p38768 a b)
theorem p38770 : (c2125 a b) = (c4389 a b) := tc_sym (p38740 a b)
theorem p38771 : (c2124 a b) = (c4390 a b) := tc_col a b (p38770 a b) (p6698 a b) (p15018 a b)
theorem p38772 : (c4390 a b) = (c2124 a b) := tc_sym (p38771 a b)
theorem p38773 : (c2125 a b) = (c4389 a b) := tc_sym (p38740 a b)
theorem p38774 : (c2125 a b) * TCGen.eval a b TCGen.B = (c4392 a b) := tc_cong a b (p38773 a b) (p15024 a b) rfl
theorem p38775 : (c4392 a b) * TCGen.eval a b TCGen.b = (c2125 a b) := tc_inv a b (p38774 a b)
theorem p38776 : (c2150 a b) = (c7090 a b) := tc_sym (p38743 a b)
theorem p38777 : (c2357 a b) = (c7091 a b) := tc_col a b (p38776 a b) (p7576 a b) (p28269 a b)
theorem p38778 : (c7091 a b) = (c2357 a b) := tc_sym (p38777 a b)
theorem p38779 : (c5666 a b) = (c6910 a b) := tc_sym (p38747 a b)
theorem p38780 : (c5666 a b) * TCGen.eval a b TCGen.a = (c5469 a b) := tc_cong a b (p38779 a b) (p27720 a b) rfl
theorem p38781 : (c5469 a b) * TCGen.eval a b TCGen.A = (c5666 a b) := tc_inv a b (p38780 a b)
theorem p38782 : (c5666 a b) = (c6910 a b) := tc_sym (p38747 a b)
theorem p38783 : (c7154 a b) = (c6930 a b) := tc_col a b (p38782 a b) (p32185 a b) (p27785 a b)
theorem p38784 : (c6930 a b) = (c7154 a b) := tc_sym (p38783 a b)
theorem p38785 : (c7154 a b) = (c6930 a b) := tc_sym (p38784 a b)
theorem p38786 : (c5666 a b) = (c6910 a b) := tc_sym (p38747 a b)
theorem p38787 : (c3543 a b) = (c6909 a b) := tc_col a b (p38786 a b) (p22077 a b) (p27690 a b)
theorem p38788 : (c6909 a b) = (c3543 a b) := tc_sym (p38787 a b)
theorem p38789 : (c5666 a b) = (c6910 a b) := tc_sym (p38747 a b)
theorem p38790 : (c5666 a b) * TCGen.eval a b TCGen.B = (c6928 a b) := tc_cong a b (p38789 a b) (p27788 a b) rfl
theorem p38791 : (c6928 a b) * TCGen.eval a b TCGen.b = (c5666 a b) := tc_inv a b (p38790 a b)
theorem p38792 : (c1804 a b) = (c4615 a b) := tc_sym (p38751 a b)
theorem p38793 : (c1804 a b) * TCGen.eval a b TCGen.A = (c4614 a b) := tc_cong a b (p38792 a b) (p15928 a b) rfl
theorem p38794 : (c4614 a b) * TCGen.eval a b TCGen.a = (c1804 a b) := tc_inv a b (p38793 a b)
theorem p38795 : (c1804 a b) = (c4615 a b) := tc_sym (p38751 a b)
theorem p38796 : (c1805 a b) = (c4616 a b) := tc_col a b (p38795 a b) (p5587 a b) (p15929 a b)
theorem p38797 : (c4616 a b) = (c1805 a b) := tc_sym (p38796 a b)
theorem p38798 : (c4633 a b) = (c5357 a b) := tc_sym (p38754 a b)
theorem p38799 : (c4633 a b) * TCGen.eval a b TCGen.A = (c2696 a b) := tc_cong a b (p38798 a b) (p34656 a b) rfl
theorem p38800 : (c2696 a b) * TCGen.eval a b TCGen.a = (c4633 a b) := tc_inv a b (p38799 a b)
theorem p38801 : (c1187 a b) = (c7565 a b) := tc_sym (p38760 a b)
theorem p38802 : (c1187 a b) * TCGen.eval a b TCGen.B = (c7564 a b) := tc_cong a b (p38801 a b) (p33375 a b) rfl
theorem p38803 : (c7564 a b) * TCGen.eval a b TCGen.b = (c1187 a b) := tc_inv a b (p38802 a b)
theorem p38804 : (c2124 a b) = (c4390 a b) := tc_sym (p38772 a b)
theorem p38805 : (c2123 a b) = (c4526 a b) := tc_col a b (p38804 a b) (p6696 a b) (p20576 a b)
theorem p38806 : (c4526 a b) = (c2123 a b) := tc_sym (p38805 a b)
theorem p38807 : (c2124 a b) = (c4390 a b) := tc_sym (p38772 a b)
theorem p38808 : (c2124 a b) * TCGen.eval a b TCGen.b = (c4391 a b) := tc_cong a b (p38807 a b) (p15020 a b) rfl
theorem p38809 : (c4391 a b) * TCGen.eval a b TCGen.B = (c2124 a b) := tc_inv a b (p38808 a b)
theorem p38810 : (c2357 a b) = (c7091 a b) := tc_sym (p38778 a b)
theorem p38811 : (c2358 a b) = (c5332 a b) := tc_col a b (p38810 a b) (p7578 a b) (p28271 a b)
theorem p38812 : (c5332 a b) = (c2358 a b) := tc_sym (p38811 a b)
theorem p38813 : (c6930 a b) = (c7154 a b) := tc_sym (p38785 a b)
theorem p38814 : (c6930 a b) * TCGen.eval a b TCGen.a = (c5666 a b) := tc_cong a b (p38813 a b) (p32184 a b) rfl
theorem p38815 : (c5666 a b) * TCGen.eval a b TCGen.A = (c6930 a b) := tc_inv a b (p38814 a b)
theorem p38816 : (c6930 a b) = (c7154 a b) := tc_sym (p38785 a b)
theorem p38817 : (c6978 a b) = (c7155 a b) := tc_col a b (p38816 a b) (p27909 a b) (p30399 a b)
theorem p38818 : (c7155 a b) = (c6978 a b) := tc_sym (p38817 a b)
theorem p38819 : (c6930 a b) = (c7154 a b) := tc_sym (p38785 a b)
theorem p38820 : (c6963 a b) = (c7153 a b) := tc_col a b (p38819 a b) (p27871 a b) (p30398 a b)
theorem p38821 : (c7153 a b) = (c6963 a b) := tc_sym (p38820 a b)
theorem p38822 : (c3543 a b) = (c6909 a b) := tc_sym (p38788 a b)
theorem p38823 : (c3542 a b) = (c6908 a b) := tc_col a b (p38822 a b) (p11468 a b) (p27688 a b)
theorem p38824 : (c6908 a b) = (c3542 a b) := tc_sym (p38823 a b)
theorem p38825 : (c3543 a b) = (c6909 a b) := tc_sym (p38788 a b)
theorem p38826 : (c5916 a b) = (c7017 a b) := tc_col a b (p38825 a b) (p32165 a b) (p28002 a b)
theorem p38827 : (c7017 a b) = (c5916 a b) := tc_sym (p38826 a b)
theorem p38828 : (c1805 a b) = (c4616 a b) := tc_sym (p38797 a b)
theorem p38829 : (c1806 a b) = (c4617 a b) := tc_col a b (p38828 a b) (p5589 a b) (p15931 a b)
theorem p38830 : (c4617 a b) = (c1806 a b) := tc_sym (p38829 a b)
theorem p38831 : (c2123 a b) = (c4526 a b) := tc_sym (p38806 a b)
theorem p38832 : (c2123 a b) * TCGen.eval a b TCGen.A = (c4525 a b) := tc_cong a b (p38831 a b) (p15436 a b) rfl
theorem p38833 : (c4525 a b) * TCGen.eval a b TCGen.a = (c2123 a b) := tc_inv a b (p38832 a b)
theorem p38834 : (c2358 a b) = (c5332 a b) := tc_sym (p38812 a b)
theorem p38835 : (c2359 a b) = (c5336 a b) := tc_col a b (p38834 a b) (p7580 a b) (p20462 a b)
theorem p38836 : (c5336 a b) = (c2359 a b) := tc_sym (p38835 a b)
theorem p38837 : (c2358 a b) = (c5332 a b) := tc_sym (p38812 a b)
theorem p38838 : (c2358 a b) * TCGen.eval a b TCGen.A = (c964 a b) := tc_cong a b (p38837 a b) (p20450 a b) rfl
theorem p38839 : (c964 a b) * TCGen.eval a b TCGen.a = (c2358 a b) := tc_inv a b (p38838 a b)
theorem p38840 : (c6978 a b) = (c7155 a b) := tc_sym (p38818 a b)
theorem p38841 : (c6978 a b) * TCGen.eval a b TCGen.b = (c1848 a b) := tc_cong a b (p38840 a b) (p30401 a b) rfl
theorem p38843 : (c6963 a b) = (c7153 a b) := tc_sym (p38821 a b)
theorem p38844 : (c6963 a b) * TCGen.eval a b TCGen.a = (c7341 a b) := tc_cong a b (p38843 a b) (p32170 a b) rfl
theorem p38845 : (c7341 a b) * TCGen.eval a b TCGen.A = (c6963 a b) := tc_inv a b (p38844 a b)
theorem p38846 : (c6963 a b) = (c7153 a b) := tc_sym (p38821 a b)
theorem p38847 : (c6962 a b) = (c7149 a b) := tc_col a b (p38846 a b) (p27869 a b) (p30396 a b)
theorem p38848 : (c7149 a b) = (c6962 a b) := tc_sym (p38847 a b)
theorem p38849 : (c3542 a b) = (c6908 a b) := tc_sym (p38824 a b)
theorem p38850 : (c3628 a b) = (c6907 a b) := tc_col a b (p38849 a b) (p32074 a b) (p27686 a b)
theorem p38851 : (c6907 a b) = (c3628 a b) := tc_sym (p38850 a b)
theorem p38852 : (c5916 a b) = (c7017 a b) := tc_sym (p38827 a b)
theorem p38853 : (c5916 a b) * TCGen.eval a b TCGen.A = (c7027 a b) := tc_cong a b (p38852 a b) (p28109 a b) rfl
theorem p38854 : (c7027 a b) * TCGen.eval a b TCGen.a = (c5916 a b) := tc_inv a b (p38853 a b)
theorem p38855 : (c5916 a b) = (c7017 a b) := tc_sym (p38827 a b)
theorem p38856 : (c5917 a b) = (c7016 a b) := tc_col a b (p38855 a b) (p23716 a b) (p28000 a b)
theorem p38857 : (c7016 a b) = (c5917 a b) := tc_sym (p38856 a b)
theorem p38858 : (c1806 a b) = (c4617 a b) := tc_sym (p38830 a b)
theorem p38859 : (c4801 a b) = (c1923 a b) := tc_col a b (p38858 a b) (p34712 a b) (p15933 a b)
theorem p38860 : (c1923 a b) = (c4801 a b) := tc_sym (p38859 a b)
theorem p38861 : (c4801 a b) = (c1923 a b) := tc_sym (p38860 a b)
theorem p38862 : (c2359 a b) = (c5336 a b) := tc_sym (p38836 a b)
theorem p38863 : (c2359 a b) * TCGen.eval a b TCGen.a = (c5337 a b) := tc_cong a b (p38862 a b) (p20464 a b) rfl
theorem p38864 : (c5337 a b) * TCGen.eval a b TCGen.A = (c2359 a b) := tc_inv a b (p38863 a b)
theorem p38865 : (c6962 a b) = (c7149 a b) := tc_sym (p38848 a b)
theorem p38866 : (c3053 a b) = (c1870 a b) := tc_col a b (p38865 a b) (p27867 a b) (p30384 a b)
theorem p38867 : (c1870 a b) = (c3053 a b) := tc_sym (p38866 a b)
theorem p38868 : (c3053 a b) = (c1870 a b) := tc_sym (p38867 a b)
theorem p38869 : (c6962 a b) = (c7149 a b) := tc_sym (p38848 a b)
theorem p38870 : (c6962 a b) * TCGen.eval a b TCGen.b = (c7346 a b) := tc_cong a b (p38869 a b) (p32186 a b) rfl
theorem p38871 : (c7346 a b) * TCGen.eval a b TCGen.B = (c6962 a b) := tc_inv a b (p38870 a b)
theorem p38872 : (c6962 a b) = (c7149 a b) := tc_sym (p38848 a b)
theorem p38873 : (c6962 a b) * TCGen.eval a b TCGen.B = (c1651 a b) := tc_cong a b (p38872 a b) (p30385 a b) rfl
theorem p38874 : (c1651 a b) * TCGen.eval a b TCGen.b = (c6962 a b) := tc_inv a b (p38873 a b)
theorem p38875 : (c3628 a b) = (c6907 a b) := tc_sym (p38851 a b)
theorem p38876 : (c4463 a b) = (c6906 a b) := tc_col a b (p38875 a b) (p35809 a b) (p27684 a b)
theorem p38877 : (c6906 a b) = (c4463 a b) := tc_sym (p38876 a b)
theorem p38878 : (c5917 a b) = (c7016 a b) := tc_sym (p38857 a b)
theorem p38879 : (c5917 a b) * TCGen.eval a b TCGen.A = (c7015 a b) := tc_cong a b (p38878 a b) (p27998 a b) rfl
theorem p38881 : (c1923 a b) = (c4801 a b) := tc_sym (p38861 a b)
theorem p38882 : (c1923 a b) * TCGen.eval a b TCGen.A = (c1806 a b) := tc_cong a b (p38881 a b) (p34713 a b) rfl
theorem p38883 : (c1806 a b) * TCGen.eval a b TCGen.a = (c1923 a b) := tc_inv a b (p38882 a b)
theorem p38884 : (c1923 a b) = (c4801 a b) := tc_sym (p38861 a b)
theorem p38885 : (c1923 a b) * TCGen.eval a b TCGen.b = (c4800 a b) := tc_cong a b (p38884 a b) (p16477 a b) rfl
theorem p38886 : (c4800 a b) * TCGen.eval a b TCGen.B = (c1923 a b) := tc_inv a b (p38885 a b)
theorem p38887 : (c1923 a b) = (c4801 a b) := tc_sym (p38861 a b)
theorem p38888 : (c1922 a b) = (c4795 a b) := tc_col a b (p38887 a b) (p6001 a b) (p16478 a b)
theorem p38889 : (c4795 a b) = (c1922 a b) := tc_sym (p38888 a b)
theorem p38890 : (c1870 a b) = (c3053 a b) := tc_sym (p38868 a b)
theorem p38891 : (c1870 a b) * TCGen.eval a b TCGen.a = (c6962 a b) := tc_cong a b (p38890 a b) (p27866 a b) rfl
theorem p38892 : (c6962 a b) * TCGen.eval a b TCGen.A = (c1870 a b) := tc_inv a b (p38891 a b)
theorem p38893 : (c1870 a b) = (c3053 a b) := tc_sym (p38868 a b)
theorem p38894 : (c1871 a b) = (c3031 a b) := tc_col a b (p38893 a b) (p5797 a b) (p10002 a b)
theorem p38895 : (c3031 a b) = (c1871 a b) := tc_sym (p38894 a b)
theorem p38896 : (c1870 a b) = (c3053 a b) := tc_sym (p38868 a b)
theorem p38897 : (c1870 a b) * TCGen.eval a b TCGen.B = (c2615 a b) := tc_cong a b (p38896 a b) (p24857 a b) rfl
theorem p38898 : (c2615 a b) * TCGen.eval a b TCGen.b = (c1870 a b) := tc_inv a b (p38897 a b)
theorem p38899 : (c4463 a b) = (c6906 a b) := tc_sym (p38877 a b)
theorem p38900 : (c4464 a b) = (c6905 a b) := tc_col a b (p38899 a b) (p15234 a b) (p27682 a b)
theorem p38901 : (c6905 a b) = (c4464 a b) := tc_sym (p38900 a b)
theorem p38902 : (c1922 a b) = (c4795 a b) := tc_sym (p38889 a b)
theorem p38903 : (c1921 a b) = (c4781 a b) := tc_col a b (p38902 a b) (p5999 a b) (p16463 a b)
theorem p38904 : (c4781 a b) = (c1921 a b) := tc_sym (p38903 a b)
theorem p38905 : (c1922 a b) = (c4795 a b) := tc_sym (p38889 a b)
theorem p38906 : (c514 a b) = (c4839 a b) := tc_col a b (p38905 a b) (p37403 a b) (p16608 a b)
theorem p38907 : (c4839 a b) = (c514 a b) := tc_sym (p38906 a b)
theorem p38908 : (c1922 a b) = (c4795 a b) := tc_sym (p38889 a b)
theorem p38909 : (c1922 a b) * TCGen.eval a b TCGen.B = (c4794 a b) := tc_cong a b (p38908 a b) (p16462 a b) rfl
theorem p38910 : (c4794 a b) * TCGen.eval a b TCGen.b = (c1922 a b) := tc_inv a b (p38909 a b)
theorem p38911 : (c1871 a b) = (c3031 a b) := tc_sym (p38895 a b)
theorem p38912 : (c7143 a b) = (c3032 a b) := tc_col a b (p38911 a b) (p30359 a b) (p9953 a b)
theorem p38913 : (c3032 a b) = (c7143 a b) := tc_sym (p38912 a b)
theorem p38914 : (c7143 a b) = (c3032 a b) := tc_sym (p38913 a b)
theorem p38915 : (c1871 a b) = (c3031 a b) := tc_sym (p38895 a b)
theorem p38916 : (c1872 a b) = (c3099 a b) := tc_col a b (p38915 a b) (p5799 a b) (p10125 a b)
theorem p38917 : (c3099 a b) = (c1872 a b) := tc_sym (p38916 a b)
theorem p38918 : (c1871 a b) = (c3031 a b) := tc_sym (p38895 a b)
theorem p38919 : (c1871 a b) * TCGen.eval a b TCGen.b = (c2602 a b) := tc_cong a b (p38918 a b) (p9952 a b) rfl
theorem p38920 : (c2602 a b) * TCGen.eval a b TCGen.B = (c1871 a b) := tc_inv a b (p38919 a b)
theorem p38921 : (c4464 a b) = (c6905 a b) := tc_sym (p38901 a b)
theorem p38922 : (c4465 a b) = (c6904 a b) := tc_col a b (p38921 a b) (p15236 a b) (p27680 a b)
theorem p38923 : (c6904 a b) = (c4465 a b) := tc_sym (p38922 a b)
theorem p38924 : (c1921 a b) = (c4781 a b) := tc_sym (p38904 a b)
theorem p38925 : (c1921 a b) * TCGen.eval a b TCGen.a = (c515 a b) := tc_cong a b (p38924 a b) (p21366 a b) rfl
theorem p38926 : (c515 a b) * TCGen.eval a b TCGen.A = (c1921 a b) := tc_inv a b (p38925 a b)
theorem p38927 : (c1921 a b) = (c4781 a b) := tc_sym (p38904 a b)
theorem p38928 : (c4889 a b) = (c1079 a b) := tc_col a b (p38927 a b) (p37406 a b) (p16429 a b)
theorem p38929 : (c1079 a b) = (c4889 a b) := tc_sym (p38928 a b)
theorem p38930 : (c4889 a b) = (c1079 a b) := tc_sym (p38929 a b)
theorem p38931 : (c1921 a b) = (c4781 a b) := tc_sym (p38904 a b)
theorem p38932 : (c1777 a b) = (c4780 a b) := tc_col a b (p38931 a b) (p7862 a b) (p16425 a b)
theorem p38933 : (c4780 a b) = (c1777 a b) := tc_sym (p38932 a b)
theorem p38934 : (c514 a b) = (c4839 a b) := tc_sym (p38907 a b)
theorem p38935 : (c7821 a b) = (c4838 a b) := tc_col a b (p38934 a b) (p37425 a b) (p16606 a b)
theorem p38936 : (c4838 a b) = (c7821 a b) := tc_sym (p38935 a b)
theorem p38937 : (c7821 a b) = (c4838 a b) := tc_sym (p38936 a b)
theorem p38938 : (c3032 a b) = (c7143 a b) := tc_sym (p38914 a b)
theorem p38939 : (c3032 a b) * TCGen.eval a b TCGen.A = (c1871 a b) := tc_cong a b (p38938 a b) (p30360 a b) rfl
theorem p38940 : (c1871 a b) * TCGen.eval a b TCGen.a = (c3032 a b) := tc_inv a b (p38939 a b)
theorem p38941 : (c3032 a b) = (c7143 a b) := tc_sym (p38914 a b)
theorem p38942 : (c3032 a b) * TCGen.eval a b TCGen.B = (c7144 a b) := tc_cong a b (p38941 a b) (p30361 a b) rfl
theorem p38943 : (c7144 a b) * TCGen.eval a b TCGen.b = (c3032 a b) := tc_inv a b (p38942 a b)
theorem p38944 : (c1872 a b) = (c3099 a b) := tc_sym (p38917 a b)
theorem p38945 : (c1609 a b) = (c3098 a b) := tc_col a b (p38944 a b) (p5801 a b) (p10123 a b)
theorem p38946 : (c3098 a b) = (c1609 a b) := tc_sym (p38945 a b)
theorem p38947 : (c4465 a b) = (c6904 a b) := tc_sym (p38923 a b)
theorem p38948 : (c4465 a b) * TCGen.eval a b TCGen.B = (c6903 a b) := tc_cong a b (p38947 a b) (p27678 a b) rfl
theorem p38949 : (c6903 a b) * TCGen.eval a b TCGen.b = (c4465 a b) := tc_inv a b (p38948 a b)
theorem p38950 : (c1079 a b) = (c4889 a b) := tc_sym (p38930 a b)
theorem p38951 : (c4874 a b) = (c4890 a b) := tc_col a b (p38950 a b) (p16699 a b) (p16741 a b)
theorem p38952 : (c4890 a b) = (c4874 a b) := tc_sym (p38951 a b)
theorem p38953 : (c1079 a b) = (c4889 a b) := tc_sym (p38930 a b)
theorem p38954 : (c1079 a b) * TCGen.eval a b TCGen.B = (c1921 a b) := tc_cong a b (p38953 a b) (p37407 a b) rfl
theorem p38955 : (c1921 a b) * TCGen.eval a b TCGen.b = (c1079 a b) := tc_inv a b (p38954 a b)
theorem p38956 : (c1777 a b) = (c4780 a b) := tc_sym (p38933 a b)
theorem p38957 : (c1778 a b) = (c7857 a b) := tc_col a b (p38956 a b) (p5515 a b) (p37599 a b)
theorem p38958 : (c7857 a b) = (c1778 a b) := tc_sym (p38957 a b)
theorem p38959 : (c1777 a b) = (c4780 a b) := tc_sym (p38933 a b)
theorem p38960 : (c1776 a b) = (c4861 a b) := tc_col a b (p38959 a b) (p5514 a b) (p16668 a b)
theorem p38961 : (c4861 a b) = (c1776 a b) := tc_sym (p38960 a b)
theorem p38962 : (c1777 a b) = (c4780 a b) := tc_sym (p38933 a b)
theorem p38963 : (c1777 a b) * TCGen.eval a b TCGen.B = (c1080 a b) := tc_cong a b (p38962 a b) (p16423 a b) rfl
theorem p38964 : (c1080 a b) * TCGen.eval a b TCGen.b = (c1777 a b) := tc_inv a b (p38963 a b)
theorem p38965 : (c4838 a b) = (c7821 a b) := tc_sym (p38937 a b)
theorem p38966 : (c4838 a b) * TCGen.eval a b TCGen.a = (c7823 a b) := tc_cong a b (p38965 a b) (p37429 a b) rfl
theorem p38967 : (c7823 a b) * TCGen.eval a b TCGen.A = (c4838 a b) := tc_inv a b (p38966 a b)
theorem p38971 : (c4838 a b) = (c7821 a b) := tc_sym (p38937 a b)
theorem p38972 : (c4838 a b) * TCGen.eval a b TCGen.b = (c7866 a b) := tc_cong a b (p38971 a b) (p37623 a b) rfl
theorem p38973 : (c7866 a b) * TCGen.eval a b TCGen.B = (c4838 a b) := tc_inv a b (p38972 a b)
theorem p38974 : (c4838 a b) = (c7821 a b) := tc_sym (p38937 a b)
theorem p38975 : (c4838 a b) * TCGen.eval a b TCGen.B = (c514 a b) := tc_cong a b (p38974 a b) (p37426 a b) rfl
theorem p38976 : (c514 a b) * TCGen.eval a b TCGen.b = (c4838 a b) := tc_inv a b (p38975 a b)
theorem p38977 : (c1609 a b) = (c3098 a b) := tc_sym (p38946 a b)
theorem p38978 : (c1591 a b) = (c3097 a b) := tc_col a b (p38977 a b) (p4994 a b) (p10121 a b)
theorem p38979 : (c3097 a b) = (c1591 a b) := tc_sym (p38978 a b)
theorem p38980 : (c4874 a b) = (c4890 a b) := tc_sym (p38952 a b)
theorem p38981 : (c4874 a b) * TCGen.eval a b TCGen.a = (c4891 a b) := tc_cong a b (p38980 a b) (p16743 a b) rfl
theorem p38982 : (c4891 a b) * TCGen.eval a b TCGen.A = (c4874 a b) := tc_inv a b (p38981 a b)
theorem p38983 : (c1778 a b) = (c7857 a b) := tc_sym (p38958 a b)
theorem p38984 : (c1778 a b) * TCGen.eval a b TCGen.b = (c7858 a b) := tc_cong a b (p38983 a b) (p37601 a b) rfl
theorem p38985 : (c7858 a b) * TCGen.eval a b TCGen.B = (c1778 a b) := tc_inv a b (p38984 a b)
theorem p38986 : (c1776 a b) = (c4861 a b) := tc_sym (p38961 a b)
theorem p38987 : (c5266 a b) = (c4860 a b) := tc_col a b (p38986 a b) (p19833 a b) (p16666 a b)
theorem p38988 : (c4860 a b) = (c5266 a b) := tc_sym (p38987 a b)
theorem p38989 : (c5266 a b) = (c4860 a b) := tc_sym (p38988 a b)
theorem p38990 : (c1591 a b) = (c3097 a b) := tc_sym (p38979 a b)
theorem p38991 : (c1623 a b) = (c3096 a b) := tc_col a b (p38990 a b) (p5028 a b) (p10119 a b)
theorem p38992 : (c3096 a b) = (c1623 a b) := tc_sym (p38991 a b)
theorem p38993 : (c4860 a b) = (c5266 a b) := tc_sym (p38989 a b)
theorem p38994 : (c4860 a b) * TCGen.eval a b TCGen.a = (c7113 a b) := tc_cong a b (p38993 a b) (p28436 a b) rfl
theorem p38995 : (c7113 a b) * TCGen.eval a b TCGen.A = (c4860 a b) := tc_inv a b (p38994 a b)
theorem p38996 : (c4860 a b) = (c5266 a b) := tc_sym (p38989 a b)
theorem p38997 : (c4859 a b) = (c4427 a b) := tc_col a b (p38996 a b) (p16664 a b) (p35985 a b)
theorem p38998 : (c4427 a b) = (c4859 a b) := tc_sym (p38997 a b)
theorem p38999 : (c4859 a b) = (c4427 a b) := tc_sym (p38998 a b)
theorem p39000 : (c4860 a b) = (c5266 a b) := tc_sym (p38989 a b)
theorem p39001 : (c4860 a b) * TCGen.eval a b TCGen.b = (c1925 a b) := tc_cong a b (p39000 a b) (p19827 a b) rfl
theorem p39002 : (c1925 a b) * TCGen.eval a b TCGen.B = (c4860 a b) := tc_inv a b (p39001 a b)
theorem p39003 : (c4860 a b) = (c5266 a b) := tc_sym (p38989 a b)
theorem p39004 : (c4860 a b) * TCGen.eval a b TCGen.B = (c1776 a b) := tc_cong a b (p39003 a b) (p19832 a b) rfl
theorem p39005 : (c1776 a b) * TCGen.eval a b TCGen.b = (c4860 a b) := tc_inv a b (p39004 a b)
theorem p39006 : (c1623 a b) = (c3096 a b) := tc_sym (p38992 a b)
theorem p39007 : (c1565 a b) = (c3095 a b) := tc_col a b (p39006 a b) (p18586 a b) (p10117 a b)
theorem p39008 : (c3095 a b) = (c1565 a b) := tc_sym (p39007 a b)
theorem p39009 : (c4427 a b) = (c4859 a b) := tc_sym (p38999 a b)
theorem p39010 : (c4427 a b) * TCGen.eval a b TCGen.a = (c4860 a b) := tc_cong a b (p39009 a b) (p16663 a b) rfl
theorem p39011 : (c4860 a b) * TCGen.eval a b TCGen.A = (c4427 a b) := tc_inv a b (p39010 a b)
theorem p39012 : (c4427 a b) = (c4859 a b) := tc_sym (p38999 a b)
theorem p39013 : (c4426 a b) = (c4858 a b) := tc_col a b (p39012 a b) (p15117 a b) (p16662 a b)
theorem p39014 : (c4858 a b) = (c4426 a b) := tc_sym (p39013 a b)
theorem p39015 : (c1565 a b) = (c3095 a b) := tc_sym (p39008 a b)
theorem p39016 : (c1566 a b) = (c3094 a b) := tc_col a b (p39015 a b) (p4773 a b) (p10115 a b)
theorem p39017 : (c3094 a b) = (c1566 a b) := tc_sym (p39016 a b)
theorem p39018 : (c4426 a b) = (c4858 a b) := tc_sym (p39014 a b)
theorem p39019 : (c4425 a b) = (c4857 a b) := tc_col a b (p39018 a b) (p15115 a b) (p16660 a b)
theorem p39020 : (c4857 a b) = (c4425 a b) := tc_sym (p39019 a b)
theorem p39021 : (c1566 a b) = (c3094 a b) := tc_sym (p39017 a b)
theorem p39022 : (c1567 a b) = (c3093 a b) := tc_col a b (p39021 a b) (p4775 a b) (p10113 a b)
theorem p39023 : (c3093 a b) = (c1567 a b) := tc_sym (p39022 a b)
theorem p39024 : (c4425 a b) = (c4857 a b) := tc_sym (p39020 a b)
theorem p39025 : (c4425 a b) * TCGen.eval a b TCGen.b = (c4856 a b) := tc_cong a b (p39024 a b) (p16658 a b) rfl
theorem p39026 : (c4856 a b) * TCGen.eval a b TCGen.B = (c4425 a b) := tc_inv a b (p39025 a b)
theorem p39027 : (c1567 a b) = (c3093 a b) := tc_sym (p39023 a b)
theorem p39028 : (c1567 a b) * TCGen.eval a b TCGen.b = (c7364 a b) := tc_cong a b (p39027 a b) (p32234 a b) rfl
theorem p39029 : (c7364 a b) * TCGen.eval a b TCGen.B = (c1567 a b) := tc_inv a b (p39028 a b)
theorem p39030 : (c1567 a b) = (c3093 a b) := tc_sym (p39023 a b)
theorem p39031 : (c1568 a b) = (c3092 a b) := tc_col a b (p39030 a b) (p4777 a b) (p10111 a b)
theorem p39032 : (c3092 a b) = (c1568 a b) := tc_sym (p39031 a b)
theorem p39033 : (c1568 a b) = (c3092 a b) := tc_sym (p39032 a b)
theorem p39034 : (c1568 a b) * TCGen.eval a b TCGen.A = (c571 a b) := tc_cong a b (p39033 a b) (p10109 a b) rfl
theorem p39035 : (c571 a b) * TCGen.eval a b TCGen.a = (c1568 a b) := tc_inv a b (p39034 a b)
theorem p39036 : (c1568 a b) = (c3092 a b) := tc_sym (p39032 a b)
theorem p39037 : (c1568 a b) * TCGen.eval a b TCGen.B = (c7365 a b) := tc_cong a b (p39036 a b) (p32238 a b) rfl
theorem p39038 : (c7365 a b) * TCGen.eval a b TCGen.b = (c1568 a b) := tc_inv a b (p39037 a b)
theorem p39039 : (c7556 a b) * TCGen.eval a b TCGen.b = (c7937 a b) := rfl
theorem p39040 : (c7937 a b) * TCGen.eval a b TCGen.B = (c7556 a b) := tc_inv a b (p39039 a b)
theorem p39041 : (c7937 a b) * TCGen.eval a b TCGen.a = (c7743 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B, TCGen.A] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c311 a b)) (p19607 a b)) (p9071 a b)) (p15957 a b)) (p3369 a b)) (p15950 a b)) (p34555 a b)) (p33354 a b)) (p39039 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c311 a b)) (p815 a b)) (p19601 a b)) (p18222 a b)) (p18586 a b)) (p18591 a b)) (p20067 a b)) (p34311 a b)) rfl
theorem p39042 : (c7743 a b) * TCGen.eval a b TCGen.A = (c7937 a b) := tc_inv a b (p39041 a b)
theorem p39043 : (c1863 a b) * TCGen.eval a b TCGen.A = (c7938 a b) := rfl
theorem p39044 : (c7938 a b) * TCGen.eval a b TCGen.a = (c1863 a b) := tc_inv a b (p39043 a b)
theorem p39046 : (c7555 a b) * TCGen.eval a b TCGen.B = (c7939 a b) := rfl
theorem p39047 : (c7939 a b) * TCGen.eval a b TCGen.b = (c7555 a b) := tc_inv a b (p39046 a b)
theorem p39048 : (c7939 a b) * TCGen.eval a b TCGen.B = (c7937 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A, TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c311 a b)) (p19607 a b)) (p9071 a b)) (p16059 a b)) (p16087 a b)) (p15950 a b)) (p34555 a b)) (p39046 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c311 a b)) (p28651 a b)) (p28604 a b)) (p18222 a b)) (p18586 a b)) (p4773 a b)) (p21101 a b)) (p34311 a b)) (p39042 a b)) rfl
theorem p39049 : (c7937 a b) * TCGen.eval a b TCGen.b = (c7939 a b) := tc_inv a b (p39048 a b)
theorem p39050 : (c933 a b) * TCGen.eval a b TCGen.a = (c7940 a b) := rfl
theorem p39051 : (c7940 a b) * TCGen.eval a b TCGen.A = (c933 a b) := tc_inv a b (p39050 a b)
theorem p39052 : (c7940 a b) * TCGen.eval a b TCGen.B = (c7941 a b) := rfl
theorem p39053 : (c7941 a b) * TCGen.eval a b TCGen.b = (c7940 a b) := tc_inv a b (p39052 a b)
theorem p39054 : (c7941 a b) * TCGen.eval a b TCGen.a = (c7942 a b) := rfl
theorem p39055 : (c7942 a b) * TCGen.eval a b TCGen.A = (c7941 a b) := tc_inv a b (p39054 a b)
theorem p39056 : (c7942 a b) * TCGen.eval a b TCGen.b = (c820 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c311 a b)) (p19607 a b)) (p3079 a b)) (p3081 a b)) (p5850 a b)) (p2789 a b)) (p2791 a b)) (p39050 a b)) (p39052 a b)) (p39054 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c311 a b)) (p28651 a b)) (p28601 a b)) (p9312 a b)) (p20838 a b)) (p38259 a b)) (p2425 a b)) rfl
theorem p39057 : (c820 a b) * TCGen.eval a b TCGen.B = (c7942 a b) := tc_inv a b (p39056 a b)
theorem p39058 : (c7621 a b) * TCGen.eval a b TCGen.b = (c2444 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B, TCGen.A] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c311 a b)) (p19607 a b)) (p3079 a b)) (p5830 a b)) (p5784 a b)) (p31826 a b)) (p36702 a b)) (p34899 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c311 a b)) (p815 a b)) (p19592 a b)) (p18372 a b)) (p19102 a b)) (p19110 a b)) (p18238 a b)) (p8007 a b)) (p7994 a b)) rfl
theorem p39059 : (c7621 a b) = (c3832 a b) := tc_col_i a b (p39058 a b) (p12660 a b) rfl
theorem p39060 : (c3832 a b) = (c7621 a b) := tc_sym (p39059 a b)
theorem p39061 : (c7621 a b) = (c3832 a b) := tc_sym (p39060 a b)
theorem p39062 : (c3832 a b) = (c7621 a b) := tc_sym (p39061 a b)
theorem p39063 : (c3832 a b) * TCGen.eval a b TCGen.a = (c4408 a b) := tc_cong a b (p39062 a b) (p34900 a b) rfl
theorem p39064 : (c4408 a b) * TCGen.eval a b TCGen.A = (c3832 a b) := tc_inv a b (p39063 a b)
theorem p39065 : (c3832 a b) = (c7621 a b) := tc_sym (p39061 a b)
theorem p39066 : (c3831 a b) = (c4410 a b) := tc_col a b (p39065 a b) (p12658 a b) (p35969 a b)
theorem p39067 : (c4410 a b) = (c3831 a b) := tc_sym (p39066 a b)
theorem p39068 : (c3831 a b) = (c4410 a b) := tc_sym (p39067 a b)
theorem p39069 : (c3831 a b) * TCGen.eval a b TCGen.A = (c4409 a b) := tc_cong a b (p39068 a b) (p15069 a b) rfl
theorem p39070 : (c4409 a b) * TCGen.eval a b TCGen.a = (c3831 a b) := tc_inv a b (p39069 a b)
theorem p39071 : (c3831 a b) = (c4410 a b) := tc_sym (p39067 a b)
theorem p39072 : (c3830 a b) = (c4411 a b) := tc_col a b (p39071 a b) (p12656 a b) (p15070 a b)
theorem p39073 : (c4411 a b) = (c3830 a b) := tc_sym (p39072 a b)
theorem p39074 : (c3830 a b) = (c4411 a b) := tc_sym (p39073 a b)
theorem p39075 : (c3830 a b) * TCGen.eval a b TCGen.a = (c6716 a b) := tc_cong a b (p39074 a b) (p27041 a b) rfl
theorem p39076 : (c6716 a b) * TCGen.eval a b TCGen.A = (c3830 a b) := tc_inv a b (p39075 a b)
theorem p39077 : (c3830 a b) = (c4411 a b) := tc_sym (p39073 a b)
theorem p39078 : (c3829 a b) = (c7139 a b) := tc_col a b (p39077 a b) (p12654 a b) (p29700 a b)
theorem p39079 : (c7139 a b) = (c3829 a b) := tc_sym (p39078 a b)
theorem p39080 : (c3830 a b) = (c4411 a b) := tc_sym (p39073 a b)
theorem p39081 : (c3830 a b) * TCGen.eval a b TCGen.b = (c3897 a b) := tc_cong a b (p39080 a b) (p19703 a b) rfl
theorem p39082 : (c3897 a b) * TCGen.eval a b TCGen.B = (c3830 a b) := tc_inv a b (p39081 a b)
theorem p39083 : (c3829 a b) = (c7139 a b) := tc_sym (p39079 a b)
theorem p39084 : (c3828 a b) = (c5896 a b) := tc_col a b (p39083 a b) (p12652 a b) (p29698 a b)
theorem p39085 : (c5896 a b) = (c3828 a b) := tc_sym (p39084 a b)
theorem p39086 : (c3828 a b) = (c5896 a b) := tc_sym (p39085 a b)
theorem p39087 : (c3828 a b) * TCGen.eval a b TCGen.a = (c1753 a b) := tc_cong a b (p39086 a b) (p23528 a b) rfl
theorem p39088 : (c1753 a b) * TCGen.eval a b TCGen.A = (c3828 a b) := tc_inv a b (p39087 a b)
theorem p39089 : (c3828 a b) = (c5896 a b) := tc_sym (p39085 a b)
theorem p39090 : (c3827 a b) = (c7421 a b) := tc_col a b (p39089 a b) (p12650 a b) (p32882 a b)
theorem p39091 : (c7421 a b) = (c3827 a b) := tc_sym (p39090 a b)
theorem p39092 : (c3827 a b) = (c7421 a b) := tc_sym (p39091 a b)
theorem p39093 : (c3702 a b) = (c4099 a b) := tc_col a b (p39092 a b) (p12648 a b) (p32898 a b)
theorem p39094 : (c4099 a b) = (c3702 a b) := tc_sym (p39093 a b)
theorem p39098 : (c3702 a b) = (c4099 a b) := tc_sym (p39094 a b)
theorem p39099 : (c3708 a b) = (c3826 a b) := tc_col a b (p39098 a b) (p12288 a b) (p13985 a b)
theorem p39100 : (c3826 a b) = (c3708 a b) := tc_sym (p39099 a b)
theorem p39101 : (c3702 a b) = (c4099 a b) := tc_sym (p39094 a b)
theorem p39102 : (c3767 a b) = (c4098 a b) := tc_col a b (p39101 a b) (p12441 a b) (p13984 a b)
theorem p39103 : (c4098 a b) = (c3767 a b) := tc_sym (p39102 a b)
theorem p39104 : (c3708 a b) = (c3826 a b) := tc_sym (p39100 a b)
theorem p39105 : (c2855 a b) = (c2974 a b) := tc_col a b (p39104 a b) (p29888 a b) (p28728 a b)
theorem p39106 : (c2974 a b) = (c2855 a b) := tc_sym (p39105 a b)
theorem p39107 : (c3708 a b) = (c3826 a b) := tc_sym (p39100 a b)
theorem p39108 : (c3755 a b) = (c7403 a b) := tc_col a b (p39107 a b) (p12411 a b) (p32694 a b)
theorem p39109 : (c7403 a b) = (c3755 a b) := tc_sym (p39108 a b)
theorem p39110 : (c3767 a b) = (c4098 a b) := tc_sym (p39103 a b)
theorem p39111 : (c3768 a b) = (c4097 a b) := tc_col a b (p39110 a b) (p12443 a b) (p13982 a b)
theorem p39112 : (c4097 a b) = (c3768 a b) := tc_sym (p39111 a b)
theorem p39113 : (c2855 a b) = (c2974 a b) := tc_sym (p39106 a b)
theorem p39114 : (c2855 a b) * TCGen.eval a b TCGen.a = (c2518 a b) := tc_cong a b (p39113 a b) (p28724 a b) rfl
theorem p39115 : (c2518 a b) * TCGen.eval a b TCGen.A = (c2855 a b) := tc_inv a b (p39114 a b)
theorem p39116 : (c2855 a b) = (c2974 a b) := tc_sym (p39106 a b)
theorem p39117 : (c2856 a b) = (c2968 a b) := tc_col a b (p39116 a b) (p9406 a b) (p28775 a b)
theorem p39118 : (c2968 a b) = (c2856 a b) := tc_sym (p39117 a b)
theorem p39119 : (c2855 a b) = (c2974 a b) := tc_sym (p39106 a b)
theorem p39120 : (c2854 a b) = (c2970 a b) := tc_col a b (p39119 a b) (p9405 a b) (p9748 a b)
theorem p39121 : (c2970 a b) = (c2854 a b) := tc_sym (p39120 a b)
theorem p39122 : (c3755 a b) = (c7403 a b) := tc_sym (p39109 a b)
theorem p39123 : (c3755 a b) * TCGen.eval a b TCGen.A = (c7402 a b) := tc_cong a b (p39122 a b) (p32692 a b) rfl
theorem p39124 : (c7402 a b) * TCGen.eval a b TCGen.a = (c3755 a b) := tc_inv a b (p39123 a b)
theorem p39125 : (c3768 a b) = (c4097 a b) := tc_sym (p39112 a b)
theorem p39126 : (c3768 a b) * TCGen.eval a b TCGen.A = (c2540 a b) := tc_cong a b (p39125 a b) (p13980 a b) rfl
theorem p39127 : (c2540 a b) * TCGen.eval a b TCGen.a = (c3768 a b) := tc_inv a b (p39126 a b)
theorem p39128 : (c3768 a b) = (c4097 a b) := tc_sym (p39112 a b)
theorem p39129 : (c3768 a b) * TCGen.eval a b TCGen.b = (c7438 a b) := tc_cong a b (p39128 a b) (p32936 a b) rfl
theorem p39130 : (c7438 a b) * TCGen.eval a b TCGen.B = (c3768 a b) := tc_inv a b (p39129 a b)
theorem p39131 : (c3768 a b) = (c4097 a b) := tc_sym (p39112 a b)
theorem p39132 : (c3768 a b) * TCGen.eval a b TCGen.B = (c4604 a b) := tc_cong a b (p39131 a b) (p23580 a b) rfl
theorem p39133 : (c4604 a b) * TCGen.eval a b TCGen.b = (c3768 a b) := tc_inv a b (p39132 a b)
theorem p39134 : (c2856 a b) = (c2968 a b) := tc_sym (p39118 a b)
theorem p39135 : (c2857 a b) = (c3701 a b) := tc_col a b (p39134 a b) (p9408 a b) (p28633 a b)
theorem p39136 : (c3701 a b) = (c2857 a b) := tc_sym (p39135 a b)
theorem p39137 : (c2856 a b) = (c2968 a b) := tc_sym (p39118 a b)
theorem p39138 : (c2856 a b) * TCGen.eval a b TCGen.A = (c2967 a b) := tc_cong a b (p39137 a b) (p9733 a b) rfl
theorem p39139 : (c2967 a b) * TCGen.eval a b TCGen.a = (c2856 a b) := tc_inv a b (p39138 a b)
theorem p39140 : (c2856 a b) = (c2968 a b) := tc_sym (p39118 a b)
theorem p39141 : (c2861 a b) = (c2969 a b) := tc_col a b (p39140 a b) (p29884 a b) (p9734 a b)
theorem p39142 : (c2969 a b) = (c2861 a b) := tc_sym (p39141 a b)
theorem p39143 : (c2854 a b) = (c2970 a b) := tc_sym (p39121 a b)
theorem p39144 : (c4951 a b) = (c2886 a b) := tc_col a b (p39143 a b) (p16940 a b) (p9738 a b)
theorem p39145 : (c2886 a b) = (c4951 a b) := tc_sym (p39144 a b)
theorem p39146 : (c4951 a b) = (c2886 a b) := tc_sym (p39145 a b)
theorem p39147 : (c2854 a b) = (c2970 a b) := tc_sym (p39121 a b)
theorem p39148 : (c2853 a b) = (c5000 a b) := tc_col a b (p39147 a b) (p9403 a b) (p17063 a b)
theorem p39149 : (c5000 a b) = (c2853 a b) := tc_sym (p39148 a b)
theorem p39150 : (c2857 a b) = (c3701 a b) := tc_sym (p39136 a b)
theorem p39151 : (c2857 a b) * TCGen.eval a b TCGen.b = (c3833 a b) := tc_cong a b (p39150 a b) (p12661 a b) rfl
theorem p39152 : (c3833 a b) * TCGen.eval a b TCGen.B = (c2857 a b) := tc_inv a b (p39151 a b)
theorem p39153 : (c2861 a b) = (c2969 a b) := tc_sym (p39142 a b)
theorem p39154 : (c2861 a b) * TCGen.eval a b TCGen.a = (c3555 a b) := tc_cong a b (p39153 a b) (p28674 a b) rfl
theorem p39155 : (c3555 a b) * TCGen.eval a b TCGen.A = (c2861 a b) := tc_inv a b (p39154 a b)
theorem p39156 : (c2861 a b) = (c2969 a b) := tc_sym (p39142 a b)
theorem p39157 : (c2861 a b) * TCGen.eval a b TCGen.A = (c4994 a b) := tc_cong a b (p39156 a b) (p17049 a b) rfl
theorem p39158 : (c4994 a b) * TCGen.eval a b TCGen.a = (c2861 a b) := tc_inv a b (p39157 a b)
theorem p39159 : (c2886 a b) = (c4951 a b) := tc_sym (p39146 a b)
theorem p39160 : (c2886 a b) * TCGen.eval a b TCGen.A = (c2854 a b) := tc_cong a b (p39159 a b) (p16941 a b) rfl
theorem p39161 : (c2854 a b) * TCGen.eval a b TCGen.a = (c2886 a b) := tc_inv a b (p39160 a b)
theorem p39162 : (c2886 a b) = (c4951 a b) := tc_sym (p39146 a b)
theorem p39163 : (c2254 a b) = (c4952 a b) := tc_col a b (p39162 a b) (p9675 a b) (p16942 a b)
theorem p39164 : (c4952 a b) = (c2254 a b) := tc_sym (p39163 a b)
theorem p39165 : (c2853 a b) = (c5000 a b) := tc_sym (p39149 a b)
theorem p39166 : (c2887 a b) = (c7411 a b) := tc_col a b (p39165 a b) (p9517 a b) (p32717 a b)
theorem p39167 : (c7411 a b) = (c2887 a b) := tc_sym (p39166 a b)
theorem p39168 : (c2853 a b) = (c5000 a b) := tc_sym (p39149 a b)
theorem p39169 : (c2891 a b) = (c4999 a b) := tc_col a b (p39168 a b) (p9527 a b) (p17061 a b)
theorem p39170 : (c4999 a b) = (c2891 a b) := tc_sym (p39169 a b)
theorem p39171 : (c2254 a b) = (c4952 a b) := tc_sym (p39164 a b)
theorem p39172 : (c5032 a b) = (c4953 a b) := tc_col a b (p39171 a b) (p17137 a b) (p16944 a b)
theorem p39173 : (c4953 a b) = (c5032 a b) := tc_sym (p39172 a b)
theorem p39174 : (c5032 a b) = (c4953 a b) := tc_sym (p39173 a b)
theorem p39175 : (c2887 a b) = (c7411 a b) := tc_sym (p39167 a b)
theorem p39176 : (c4332 a b) = (c7410 a b) := tc_col a b (p39175 a b) (p27000 a b) (p32715 a b)
theorem p39177 : (c7410 a b) = (c4332 a b) := tc_sym (p39176 a b)
theorem p39178 : (c2891 a b) = (c4999 a b) := tc_sym (p39170 a b)
theorem p39179 : (c5024 a b) = (c4998 a b) := tc_col a b (p39178 a b) (p17120 a b) (p17059 a b)
theorem p39180 : (c4998 a b) = (c5024 a b) := tc_sym (p39179 a b)
theorem p39181 : (c5024 a b) = (c4998 a b) := tc_sym (p39180 a b)
theorem p39182 : (c4953 a b) = (c5032 a b) := tc_sym (p39174 a b)
theorem p39183 : (c4953 a b) * TCGen.eval a b TCGen.A = (c2254 a b) := tc_cong a b (p39182 a b) (p17138 a b) rfl
theorem p39184 : (c2254 a b) * TCGen.eval a b TCGen.a = (c4953 a b) := tc_inv a b (p39183 a b)
theorem p39185 : (c4332 a b) = (c7410 a b) := tc_sym (p39177 a b)
theorem p39186 : (c4331 a b) = (c7409 a b) := tc_col a b (p39185 a b) (p14828 a b) (p32713 a b)
theorem p39187 : (c7409 a b) = (c4331 a b) := tc_sym (p39186 a b)
theorem p39188 : (c4998 a b) = (c5024 a b) := tc_sym (p39181 a b)
theorem p39189 : (c4998 a b) * TCGen.eval a b TCGen.a = (c2891 a b) := tc_cong a b (p39188 a b) (p17119 a b) rfl
theorem p39190 : (c2891 a b) * TCGen.eval a b TCGen.A = (c4998 a b) := tc_inv a b (p39189 a b)
theorem p39191 : (c4998 a b) = (c5024 a b) := tc_sym (p39181 a b)
theorem p39192 : (c4998 a b) * TCGen.eval a b TCGen.B = (c5023 a b) := tc_cong a b (p39191 a b) (p17118 a b) rfl
theorem p39194 : (c4331 a b) = (c7409 a b) := tc_sym (p39187 a b)
theorem p39195 : (c6669 a b) = (c7123 a b) := tc_col a b (p39194 a b) (p26948 a b) (p32711 a b)
theorem p39196 : (c7123 a b) = (c6669 a b) := tc_sym (p39195 a b)
theorem p39197 : (c6669 a b) = (c7123 a b) := tc_sym (p39196 a b)
theorem p39198 : (c6668 a b) = (c3785 a b) := tc_col a b (p39197 a b) (p26634 a b) (p37869 a b)
theorem p39199 : (c3785 a b) = (c6668 a b) := tc_sym (p39198 a b)
theorem p39200 : (c6668 a b) = (c3785 a b) := tc_sym (p39199 a b)
theorem p39201 : (c6669 a b) = (c7123 a b) := tc_sym (p39196 a b)
theorem p39202 : (c7859 a b) = (c5763 a b) := tc_col a b (p39201 a b) (p37606 a b) (p29273 a b)
theorem p39203 : (c5763 a b) = (c7859 a b) := tc_sym (p39202 a b)
theorem p39204 : (c7859 a b) = (c5763 a b) := tc_sym (p39203 a b)
theorem p39205 : (c3785 a b) = (c6668 a b) := tc_sym (p39200 a b)
theorem p39206 : (c3785 a b) * TCGen.eval a b TCGen.a = (c6669 a b) := tc_cong a b (p39205 a b) (p26633 a b) rfl
theorem p39207 : (c6669 a b) * TCGen.eval a b TCGen.A = (c3785 a b) := tc_inv a b (p39206 a b)
theorem p39208 : (c3785 a b) = (c6668 a b) := tc_sym (p39200 a b)
theorem p39209 : (c3786 a b) = (c6677 a b) := tc_col a b (p39208 a b) (p12495 a b) (p26664 a b)
theorem p39210 : (c6677 a b) = (c3786 a b) := tc_sym (p39209 a b)
theorem p39211 : (c3785 a b) = (c6668 a b) := tc_sym (p39200 a b)
theorem p39212 : (c2532 a b) = (c6667 a b) := tc_col a b (p39211 a b) (p37871 a b) (p26632 a b)
theorem p39213 : (c6667 a b) = (c2532 a b) := tc_sym (p39212 a b)
theorem p39214 : (c5763 a b) = (c7859 a b) := tc_sym (p39204 a b)
theorem p39215 : (c5763 a b) * TCGen.eval a b TCGen.a = (c7858 a b) := tc_cong a b (p39214 a b) (p37604 a b) rfl
theorem p39216 : (c7858 a b) * TCGen.eval a b TCGen.A = (c5763 a b) := tc_inv a b (p39215 a b)
theorem p39217 : (c5763 a b) = (c7859 a b) := tc_sym (p39204 a b)
theorem p39218 : (c5763 a b) * TCGen.eval a b TCGen.B = (c6669 a b) := tc_cong a b (p39217 a b) (p37605 a b) rfl
theorem p39219 : (c6669 a b) * TCGen.eval a b TCGen.b = (c5763 a b) := tc_inv a b (p39218 a b)
theorem p39220 : (c3786 a b) = (c6677 a b) := tc_sym (p39210 a b)
theorem p39221 : (c2531 a b) = (c6676 a b) := tc_col a b (p39220 a b) (p37968 a b) (p26662 a b)
theorem p39222 : (c6676 a b) = (c2531 a b) := tc_sym (p39221 a b)
theorem p39223 : (c2532 a b) = (c6667 a b) := tc_sym (p39213 a b)
theorem p39224 : (c2531 a b) = (c6666 a b) := tc_col a b (p39223 a b) (p8319 a b) (p26630 a b)
theorem p39225 : (c6666 a b) = (c2531 a b) := tc_sym (p39224 a b)
theorem p39226 : (c2531 a b) = (c6676 a b) := tc_sym (p39222 a b)
theorem p39227 : (c2530 a b) = (c6675 a b) := tc_col a b (p39226 a b) (p8317 a b) (p26660 a b)
theorem p39228 : (c6675 a b) = (c2530 a b) := tc_sym (p39227 a b)
theorem p39229 : (c2531 a b) = (c6666 a b) := tc_sym (p39225 a b)
theorem p39230 : (c2530 a b) = (c6665 a b) := tc_col a b (p39229 a b) (p8317 a b) (p26628 a b)
theorem p39231 : (c6665 a b) = (c2530 a b) := tc_sym (p39230 a b)
theorem p39232 : (c2530 a b) = (c6675 a b) := tc_sym (p39228 a b)
theorem p39233 : (c7923 a b) = (c2392 a b) := tc_col a b (p39232 a b) (p37952 a b) (p36559 a b)
theorem p39234 : (c2392 a b) = (c7923 a b) := tc_sym (p39233 a b)
theorem p39235 : (c7923 a b) = (c2392 a b) := tc_sym (p39234 a b)
theorem p39236 : (c2530 a b) = (c6665 a b) := tc_sym (p39231 a b)
theorem p39237 : (c7923 a b) = (c6584 a b) := tc_col a b (p39236 a b) (p37952 a b) (p26626 a b)
theorem p39238 : (c2392 a b) = (c7923 a b) := tc_sym (p39235 a b)
theorem p39239 : (c2392 a b) = (c6584 a b) := tc_trans (p39238 a b) (p39237 a b)
theorem p39240 : (c6584 a b) = (c2392 a b) := tc_sym (p39239 a b)
theorem p39241 : (c2392 a b) = (c7923 a b) := tc_sym (p39235 a b)
theorem p39242 : (c2392 a b) * TCGen.eval a b TCGen.a = (c2530 a b) := tc_cong a b (p39241 a b) (p37951 a b) rfl
theorem p39243 : (c2530 a b) * TCGen.eval a b TCGen.A = (c2392 a b) := tc_inv a b (p39242 a b)
theorem p39244 : (c2392 a b) = (c7923 a b) := tc_sym (p39235 a b)
theorem p39245 : (c2392 a b) * TCGen.eval a b TCGen.B = (c7922 a b) := tc_cong a b (p39244 a b) (p37950 a b) rfl
theorem p39246 : (c7922 a b) * TCGen.eval a b TCGen.b = (c2392 a b) := tc_inv a b (p39245 a b)
theorem p39247 : (c2392 a b) = (c6584 a b) := tc_sym (p39240 a b)
theorem p39248 : (c2393 a b) = (c6583 a b) := tc_col a b (p39247 a b) (p7668 a b) (p26348 a b)
theorem p39249 : (c6583 a b) = (c2393 a b) := tc_sym (p39248 a b)
theorem p39250 : (c2392 a b) = (c6584 a b) := tc_sym (p39240 a b)
theorem p39251 : (c7922 a b) = (c373 a b) := tc_col a b (p39250 a b) (p39245 a b) (p36665 a b)
theorem p39252 : (c373 a b) = (c7922 a b) := tc_sym (p39251 a b)
theorem p39253 : (c7922 a b) = (c373 a b) := tc_sym (p39252 a b)
theorem p39254 : (c2393 a b) = (c6583 a b) := tc_sym (p39249 a b)
theorem p39255 : (c837 a b) = (c6582 a b) := tc_col a b (p39254 a b) (p36488 a b) (p26346 a b)
theorem p39256 : (c6582 a b) = (c837 a b) := tc_sym (p39255 a b)
theorem p39257 : (c373 a b) = (c7922 a b) := tc_sym (p39253 a b)
theorem p39258 : (c6661 a b) = (c4650 a b) := tc_col a b (p39257 a b) (p36661 a b) (p37948 a b)
theorem p39259 : (c4650 a b) = (c6661 a b) := tc_sym (p39258 a b)
theorem p39260 : (c6661 a b) = (c4650 a b) := tc_sym (p39259 a b)
theorem p39261 : (c373 a b) = (c7922 a b) := tc_sym (p39253 a b)
theorem p39262 : (c373 a b) * TCGen.eval a b TCGen.b = (c2392 a b) := tc_cong a b (p39261 a b) (p39246 a b) rfl
theorem p39263 : (c2392 a b) * TCGen.eval a b TCGen.B = (c373 a b) := tc_inv a b (p39262 a b)
theorem p39264 : (c837 a b) = (c6582 a b) := tc_sym (p39256 a b)
theorem p39265 : (c6588 a b) = (c6581 a b) := tc_col a b (p39264 a b) (p26360 a b) (p26344 a b)
theorem p39266 : (c6581 a b) = (c6588 a b) := tc_sym (p39265 a b)
theorem p39267 : (c6588 a b) = (c6581 a b) := tc_sym (p39266 a b)
theorem p39268 : (c4650 a b) = (c6661 a b) := tc_sym (p39260 a b)
theorem p39269 : (c4650 a b) * TCGen.eval a b TCGen.a = (c373 a b) := tc_cong a b (p39268 a b) (p36662 a b) rfl
theorem p39270 : (c373 a b) * TCGen.eval a b TCGen.A = (c4650 a b) := tc_inv a b (p39269 a b)
theorem p39271 : (c6581 a b) = (c6588 a b) := tc_sym (p39267 a b)
theorem p39272 : (c6581 a b) * TCGen.eval a b TCGen.B = (c837 a b) := tc_cong a b (p39271 a b) (p26361 a b) rfl
theorem p39274 : (c7469 a b) * TCGen.eval a b TCGen.a = (c7943 a b) := rfl
theorem p39276 : (c7943 a b) * TCGen.eval a b TCGen.B = (c7944 a b) := rfl
theorem p39278 : (c7944 a b) * TCGen.eval a b TCGen.a = (c7945 a b) := rfl
theorem p39280 : (c7945 a b) * TCGen.eval a b TCGen.a = (c2532 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c312 a b)) (p817 a b)) (p19607 a b)) (p9071 a b)) (p16059 a b)) (p16061 a b)) (p34585 a b)) (p39274 a b)) (p39276 a b)) (p39278 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c312 a b)) (p3962 a b)) (p19500 a b)) (p1456 a b)) (p15970 a b)) (p4306 a b)) (p15975 a b)) rfl
theorem p39282 : (c7628 a b) * TCGen.eval a b TCGen.a = (c1510 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a, TCGen.a, TCGen.b, TCGen.b, TCGen.a] [TCGen.B, TCGen.B, TCGen.A, TCGen.A, TCGen.B, TCGen.B] [TCGen.a, TCGen.a, TCGen.b, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c312 a b)) (p817 a b)) (p19607 a b)) (p3079 a b)) (p5833 a b)) (p5557 a b)) (p3423 a b)) (p5463 a b)) (p33085 a b)) (p35229 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c312 a b)) (p818 a b)) (p3658 a b)) (p3645 a b)) (p2471 a b)) (p2469 a b)) (p4546 a b)) rfl
theorem p39283 : (c1510 a b) * TCGen.eval a b TCGen.A = (c7628 a b) := tc_inv a b (p39282 a b)
theorem p39284 : (c1509 a b) * TCGen.eval a b TCGen.B = (c840 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.B, TCGen.a, TCGen.a, TCGen.B] [TCGen.b, TCGen.b, TCGen.A, TCGen.A] [TCGen.a, TCGen.a, TCGen.B, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c312 a b)) (p817 a b)) (p19607 a b)) (p991 a b)) (p3083 a b)) (p5557 a b)) (p3423 a b)) (p5567 a b)) (p5611 a b)) (p35229 a b)) (p39282 a b)) (p4544 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c312 a b)) (p3962 a b)) (p4217 a b)) (p3645 a b)) (p2471 a b)) rfl
theorem p39285 : (c1509 a b) = (c1425 a b) := tc_col_i a b (p39284 a b) (p4287 a b) rfl
theorem p39286 : (c1425 a b) = (c1509 a b) := tc_sym (p39285 a b)
theorem p39287 : (c1509 a b) = (c1425 a b) := tc_sym (p39286 a b)
theorem p39288 : (c1425 a b) = (c1509 a b) := tc_sym (p39287 a b)
theorem p39289 : (c1423 a b) = (c1508 a b) := tc_col a b (p39288 a b) (p4285 a b) (p4542 a b)
theorem p39290 : (c1508 a b) = (c1423 a b) := tc_sym (p39289 a b)
theorem p39291 : (c1425 a b) = (c1509 a b) := tc_sym (p39287 a b)
theorem p39292 : (c1512 a b) = (c1510 a b) := tc_col a b (p39291 a b) (p4587 a b) (p4543 a b)
theorem p39293 : (c1510 a b) = (c1512 a b) := tc_sym (p39292 a b)
theorem p39294 : (c1512 a b) = (c1510 a b) := tc_sym (p39293 a b)
theorem p39295 : (c1423 a b) = (c1508 a b) := tc_sym (p39290 a b)
theorem p39296 : (c1511 a b) = (c1507 a b) := tc_col a b (p39295 a b) (p4584 a b) (p4540 a b)
theorem p39297 : (c1507 a b) = (c1511 a b) := tc_sym (p39296 a b)
theorem p39298 : (c1511 a b) = (c1507 a b) := tc_sym (p39297 a b)
theorem p39299 : (c1510 a b) = (c1512 a b) := tc_sym (p39294 a b)
theorem p39300 : (c7628 a b) = (c7828 a b) := tc_col a b (p39299 a b) (p39283 a b) (p37481 a b)
theorem p39301 : (c7828 a b) = (c7628 a b) := tc_sym (p39300 a b)
theorem p39302 : (c1510 a b) = (c1512 a b) := tc_sym (p39294 a b)
theorem p39303 : (c1510 a b) * TCGen.eval a b TCGen.B = (c1425 a b) := tc_cong a b (p39302 a b) (p4588 a b) rfl
theorem p39304 : (c1425 a b) * TCGen.eval a b TCGen.b = (c1510 a b) := tc_inv a b (p39303 a b)
theorem p39305 : (c1507 a b) = (c1511 a b) := tc_sym (p39298 a b)
theorem p39306 : (c2562 a b) = (c2563 a b) := tc_col a b (p39305 a b) (p8394 a b) (p8398 a b)
theorem p39307 : (c2563 a b) = (c2562 a b) := tc_sym (p39306 a b)
theorem p39308 : (c1507 a b) = (c1511 a b) := tc_sym (p39298 a b)
theorem p39309 : (c1507 a b) * TCGen.eval a b TCGen.b = (c1423 a b) := tc_cong a b (p39308 a b) (p4585 a b) rfl
theorem p39310 : (c1423 a b) * TCGen.eval a b TCGen.B = (c1507 a b) := tc_inv a b (p39309 a b)
theorem p39311 : (c7628 a b) = (c7828 a b) := tc_sym (p39301 a b)
theorem p39312 : (c7627 a b) = (c7827 a b) := tc_col a b (p39311 a b) (p33590 a b) (p37479 a b)
theorem p39313 : (c7827 a b) = (c7627 a b) := tc_sym (p39312 a b)
theorem p39314 : (c2562 a b) = (c2563 a b) := tc_sym (p39307 a b)
theorem p39315 : (c2303 a b) = (c2996 a b) := tc_col a b (p39314 a b) (p8396 a b) (p9824 a b)
theorem p39316 : (c2996 a b) = (c2303 a b) := tc_sym (p39315 a b)
theorem p39317 : (c2562 a b) = (c2563 a b) := tc_sym (p39307 a b)
theorem p39318 : (c2562 a b) * TCGen.eval a b TCGen.B = (c2564 a b) := tc_cong a b (p39317 a b) (p8400 a b) rfl
theorem p39319 : (c2564 a b) * TCGen.eval a b TCGen.b = (c2562 a b) := tc_inv a b (p39318 a b)
theorem p39320 : (c7627 a b) = (c7827 a b) := tc_sym (p39313 a b)
theorem p39321 : (c7626 a b) = (c7826 a b) := tc_col a b (p39320 a b) (p33588 a b) (p37477 a b)
theorem p39322 : (c7826 a b) = (c7626 a b) := tc_sym (p39321 a b)
theorem p39323 : (c2303 a b) = (c2996 a b) := tc_sym (p39316 a b)
theorem p39324 : (c2302 a b) = (c2995 a b) := tc_col a b (p39323 a b) (p7299 a b) (p9822 a b)
theorem p39325 : (c2995 a b) = (c2302 a b) := tc_sym (p39324 a b)
theorem p39326 : (c7626 a b) = (c7826 a b) := tc_sym (p39322 a b)
theorem p39327 : (c7626 a b) * TCGen.eval a b TCGen.b = (c7825 a b) := tc_cong a b (p39326 a b) (p37475 a b) rfl
theorem p39329 : (c2302 a b) = (c2995 a b) := tc_sym (p39325 a b)
theorem p39330 : (c2301 a b) = (c2759 a b) := tc_col a b (p39329 a b) (p7297 a b) (p9820 a b)
theorem p39331 : (c2759 a b) = (c2301 a b) := tc_sym (p39330 a b)
theorem p39332 : (c2301 a b) = (c2759 a b) := tc_sym (p39331 a b)
theorem p39333 : (c2757 a b) = (c2760 a b) := tc_col a b (p39332 a b) (p9724 a b) (p9129 a b)
theorem p39334 : (c2760 a b) = (c2757 a b) := tc_sym (p39333 a b)
theorem p39335 : (c2301 a b) = (c2759 a b) := tc_sym (p39331 a b)
theorem p39336 : (c2301 a b) * TCGen.eval a b TCGen.b = (c2391 a b) := tc_cong a b (p39335 a b) (p9128 a b) rfl
theorem p39337 : (c2391 a b) * TCGen.eval a b TCGen.B = (c2301 a b) := tc_inv a b (p39336 a b)
theorem p39338 : (c2757 a b) = (c2760 a b) := tc_sym (p39334 a b)
theorem p39339 : (c5522 a b) = (c2761 a b) := tc_col a b (p39338 a b) (p21590 a b) (p9131 a b)
theorem p39340 : (c2761 a b) = (c5522 a b) := tc_sym (p39339 a b)
theorem p39341 : (c5522 a b) = (c2761 a b) := tc_sym (p39340 a b)
theorem p39342 : (c2761 a b) = (c5522 a b) := tc_sym (p39341 a b)
theorem p39343 : (c5330 a b) = (c5521 a b) := tc_col a b (p39342 a b) (p21445 a b) (p21588 a b)
theorem p39344 : (c5521 a b) = (c5330 a b) := tc_sym (p39343 a b)
theorem p39345 : (c2761 a b) = (c5522 a b) := tc_sym (p39341 a b)
theorem p39346 : (c2761 a b) * TCGen.eval a b TCGen.b = (c2757 a b) := tc_cong a b (p39345 a b) (p21589 a b) rfl
theorem p39347 : (c2757 a b) * TCGen.eval a b TCGen.B = (c2761 a b) := tc_inv a b (p39346 a b)
theorem p39348 : (c5330 a b) = (c5521 a b) := tc_sym (p39344 a b)
theorem p39349 : (c5524 a b) = (c5520 a b) := tc_col a b (p39348 a b) (p21594 a b) (p21586 a b)
theorem p39350 : (c5520 a b) = (c5524 a b) := tc_sym (p39349 a b)
theorem p39351 : (c5524 a b) = (c5520 a b) := tc_sym (p39350 a b)
theorem p39352 : (c5520 a b) = (c5524 a b) := tc_sym (p39351 a b)
theorem p39353 : (c5520 a b) * TCGen.eval a b TCGen.b = (c5330 a b) := tc_cong a b (p39352 a b) (p21595 a b) rfl
theorem p39354 : (c5330 a b) * TCGen.eval a b TCGen.B = (c5520 a b) := tc_inv a b (p39353 a b)
theorem p39355 : (c4675 a b) * TCGen.eval a b TCGen.B = (c7946 a b) := rfl
theorem p39356 : (c7946 a b) * TCGen.eval a b TCGen.b = (c4675 a b) := tc_inv a b (p39355 a b)
theorem p39357 : (c7946 a b) * TCGen.eval a b TCGen.a = (c4903 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.a, TCGen.B, TCGen.a, TCGen.b, TCGen.a, TCGen.B] [TCGen.b, TCGen.A, TCGen.B, TCGen.A, TCGen.b, TCGen.A, TCGen.B] [TCGen.a, TCGen.b, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c312 a b)) (p817 a b)) (p28651 a b)) (p8894 a b)) (p8892 a b)) (p5069 a b)) (p13047 a b)) (p30108 a b)) (p39355 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c312 a b)) (p3962 a b)) (p19500 a b)) (p19502 a b)) (p2915 a b)) (p6508 a b)) (p31048 a b)) (p22321 a b)) rfl
theorem p39359 : (c3194 a b) * TCGen.eval a b TCGen.a = (c6618 a b) := tc_ded a b [TCGen.a, TCGen.b, TCGen.A, TCGen.b, TCGen.a, TCGen.b, TCGen.A, TCGen.b] [TCGen.B, TCGen.a, TCGen.B, TCGen.A, TCGen.B, TCGen.a, TCGen.B] [TCGen.a, TCGen.b, TCGen.A, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c312 a b)) (p817 a b)) (p28651 a b)) (p28601 a b)) (p18438 a b)) (p8547 a b)) (p10126 a b)) (p10219 a b)) (p10432 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c312 a b)) (p818 a b)) (p820 a b)) (p594 a b)) (p3576 a b)) (p3806 a b)) (p11093 a b)) (p26489 a b)) rfl
theorem p39360 : (c6618 a b) * TCGen.eval a b TCGen.A = (c3194 a b) := tc_inv a b (p39359 a b)
theorem p39361 : (c6393 a b) * TCGen.eval a b TCGen.a = (c3617 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.a, TCGen.b, TCGen.a, TCGen.a] [TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B, TCGen.A, TCGen.A, TCGen.A, TCGen.B] [TCGen.a, TCGen.a, TCGen.a, TCGen.b] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c313 a b)) (p820 a b)) (p526 a b)) (p25432 a b)) (p10933 a b)) (p25536 a b)) (p25538 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c313 a b)) (p3658 a b)) (p3645 a b)) (p2471 a b)) (p25476 a b)) (p36689 a b)) (p9451 a b)) (p9594 a b)) (p19929 a b)) (p11754 a b)) rfl
theorem p39362 : (c6393 a b) = (c6439 a b) := tc_col_i a b (p39361 a b) (p25869 a b) rfl
theorem p39363 : (c6439 a b) = (c6393 a b) := tc_sym (p39362 a b)
theorem p39364 : (c6393 a b) = (c6439 a b) := tc_sym (p39363 a b)
theorem p39365 : (c6393 a b) * TCGen.eval a b TCGen.a = (c3617 a b) := tc_cong a b (p39364 a b) (p25870 a b) rfl
theorem p39366 : (c3617 a b) * TCGen.eval a b TCGen.A = (c6393 a b) := tc_inv a b (p39365 a b)
theorem p39367 : (c6393 a b) = (c6439 a b) := tc_sym (p39363 a b)
theorem p39368 : (c6392 a b) = (c2740 a b) := tc_col a b (p39367 a b) (p25539 a b) (p37300 a b)
theorem p39369 : (c2740 a b) = (c6392 a b) := tc_sym (p39368 a b)
theorem p39370 : (c6392 a b) = (c2740 a b) := tc_sym (p39369 a b)
theorem p39371 : (c6393 a b) = (c6439 a b) := tc_sym (p39363 a b)
theorem p39372 : (c6394 a b) = (c7193 a b) := tc_col a b (p39371 a b) (p25540 a b) (p30507 a b)
theorem p39373 : (c7193 a b) = (c6394 a b) := tc_sym (p39372 a b)
theorem p39374 : (c2740 a b) = (c6392 a b) := tc_sym (p39370 a b)
theorem p39375 : (c2740 a b) * TCGen.eval a b TCGen.a = (c6393 a b) := tc_cong a b (p39374 a b) (p25538 a b) rfl
theorem p39376 : (c6393 a b) * TCGen.eval a b TCGen.A = (c2740 a b) := tc_inv a b (p39375 a b)
theorem p39377 : (c2740 a b) = (c6392 a b) := tc_sym (p39370 a b)
theorem p39378 : (c2740 a b) * TCGen.eval a b TCGen.A = (c3384 a b) := tc_cong a b (p39377 a b) (p25537 a b) rfl
theorem p39379 : (c3384 a b) * TCGen.eval a b TCGen.a = (c2740 a b) := tc_inv a b (p39378 a b)
theorem p39380 : (c2740 a b) = (c6392 a b) := tc_sym (p39370 a b)
theorem p39381 : (c2741 a b) = (c6397 a b) := tc_col a b (p39380 a b) (p9079 a b) (p25609 a b)
theorem p39382 : (c6397 a b) = (c2741 a b) := tc_sym (p39381 a b)
theorem p39383 : (c2740 a b) = (c6392 a b) := tc_sym (p39370 a b)
theorem p39384 : (c2588 a b) = (c6440 a b) := tc_col a b (p39383 a b) (p9078 a b) (p25879 a b)
theorem p39385 : (c6440 a b) = (c2588 a b) := tc_sym (p39384 a b)
theorem p39386 : (c6394 a b) = (c7193 a b) := tc_sym (p39373 a b)
theorem p39387 : (c6394 a b) * TCGen.eval a b TCGen.A = (c7192 a b) := tc_cong a b (p39386 a b) (p30505 a b) rfl
theorem p39389 : (c2741 a b) = (c6397 a b) := tc_sym (p39382 a b)
theorem p39390 : (c2741 a b) * TCGen.eval a b TCGen.a = (c1315 a b) := tc_cong a b (p39389 a b) (p25613 a b) rfl
theorem p39391 : (c1315 a b) * TCGen.eval a b TCGen.A = (c2741 a b) := tc_inv a b (p39390 a b)
theorem p39392 : (c2741 a b) = (c6397 a b) := tc_sym (p39382 a b)
theorem p39393 : (c5875 a b) = (c6398 a b) := tc_col a b (p39392 a b) (p23477 a b) (p25611 a b)
theorem p39394 : (c6398 a b) = (c5875 a b) := tc_sym (p39393 a b)
theorem p39398 : (c2588 a b) = (c6440 a b) := tc_sym (p39385 a b)
theorem p39399 : (c2651 a b) = (c6441 a b) := tc_col a b (p39398 a b) (p8799 a b) (p25881 a b)
theorem p39400 : (c6441 a b) = (c2651 a b) := tc_sym (p39399 a b)
theorem p39401 : (c2588 a b) = (c6440 a b) := tc_sym (p39385 a b)
theorem p39402 : (c2587 a b) = (c6458 a b) := tc_col a b (p39401 a b) (p8457 a b) (p25921 a b)
theorem p39403 : (c6458 a b) = (c2587 a b) := tc_sym (p39402 a b)
theorem p39404 : (c5875 a b) = (c6398 a b) := tc_sym (p39394 a b)
theorem p39405 : (c5875 a b) * TCGen.eval a b TCGen.B = (c7311 a b) := tc_cong a b (p39404 a b) (p32111 a b) rfl
theorem p39406 : (c7311 a b) * TCGen.eval a b TCGen.b = (c5875 a b) := tc_inv a b (p39405 a b)
theorem p39407 : (c2651 a b) = (c6441 a b) := tc_sym (p39400 a b)
theorem p39408 : (c5504 a b) = (c6442 a b) := tc_col a b (p39407 a b) (p21546 a b) (p25883 a b)
theorem p39409 : (c6442 a b) = (c5504 a b) := tc_sym (p39408 a b)
theorem p39410 : (c2587 a b) = (c6458 a b) := tc_sym (p39403 a b)
theorem p39411 : (c2741 a b) = (c6459 a b) := tc_col a b (p39410 a b) (p23407 a b) (p25923 a b)
theorem p39412 : (c6459 a b) = (c2741 a b) := tc_sym (p39411 a b)
theorem p39413 : (c5504 a b) = (c6442 a b) := tc_sym (p39409 a b)
theorem p39414 : (c6039 a b) = (c6443 a b) := tc_col a b (p39413 a b) (p24204 a b) (p25885 a b)
theorem p39415 : (c6443 a b) = (c6039 a b) := tc_sym (p39414 a b)
theorem p39416 : (c2741 a b) = (c6459 a b) := tc_sym (p39412 a b)
theorem p39417 : (c1315 a b) = (c6460 a b) := tc_col a b (p39416 a b) (p39390 a b) (p25925 a b)
theorem p39418 : (c6460 a b) = (c1315 a b) := tc_sym (p39417 a b)
theorem p39419 : (c6039 a b) = (c6443 a b) := tc_sym (p39415 a b)
theorem p39420 : (c6039 a b) * TCGen.eval a b TCGen.B = (c6444 a b) := tc_cong a b (p39419 a b) (p25887 a b) rfl
theorem p39422 : (c1315 a b) = (c6460 a b) := tc_sym (p39418 a b)
theorem p39423 : (c6462 a b) = (c6461 a b) := tc_col a b (p39422 a b) (p25931 a b) (p25927 a b)
theorem p39424 : (c6461 a b) = (c6462 a b) := tc_sym (p39423 a b)
theorem p39425 : (c6462 a b) = (c6461 a b) := tc_sym (p39424 a b)
theorem p39426 : (c6461 a b) = (c6462 a b) := tc_sym (p39425 a b)
theorem p39427 : (c7378 a b) = (c7382 a b) := tc_col a b (p39426 a b) (p32629 a b) (p32641 a b)
theorem p39428 : (c7382 a b) = (c7378 a b) := tc_sym (p39427 a b)
theorem p39429 : (c6461 a b) = (c6462 a b) := tc_sym (p39425 a b)
theorem p39430 : (c6471 a b) = (c6469 a b) := tc_col a b (p39429 a b) (p26036 a b) (p26030 a b)
theorem p39431 : (c6469 a b) = (c6471 a b) := tc_sym (p39430 a b)
theorem p39432 : (c6471 a b) = (c6469 a b) := tc_sym (p39431 a b)
theorem p39433 : (c6461 a b) = (c6462 a b) := tc_sym (p39425 a b)
theorem p39434 : (c6461 a b) * TCGen.eval a b TCGen.b = (c1315 a b) := tc_cong a b (p39433 a b) (p25932 a b) rfl
theorem p39435 : (c1315 a b) * TCGen.eval a b TCGen.B = (c6461 a b) := tc_inv a b (p39434 a b)
theorem p39436 : (c7378 a b) = (c7382 a b) := tc_sym (p39428 a b)
theorem p39437 : (c7379 a b) = (c7383 a b) := tc_col a b (p39436 a b) (p32631 a b) (p32643 a b)
theorem p39438 : (c7383 a b) = (c7379 a b) := tc_sym (p39437 a b)
theorem p39439 : (c6469 a b) = (c6471 a b) := tc_sym (p39432 a b)
theorem p39440 : (c6469 a b) * TCGen.eval a b TCGen.a = (c6461 a b) := tc_cong a b (p39439 a b) (p26035 a b) rfl
theorem p39441 : (c6461 a b) * TCGen.eval a b TCGen.A = (c6469 a b) := tc_inv a b (p39440 a b)
theorem p39442 : (c6469 a b) = (c6471 a b) := tc_sym (p39432 a b)
theorem p39443 : (c7350 a b) = (c7354 a b) := tc_col a b (p39442 a b) (p32197 a b) (p32207 a b)
theorem p39444 : (c7354 a b) = (c7350 a b) := tc_sym (p39443 a b)
theorem p39445 : (c6469 a b) = (c6471 a b) := tc_sym (p39432 a b)
theorem p39446 : (c6469 a b) * TCGen.eval a b TCGen.b = (c5561 a b) := tc_cong a b (p39445 a b) (p37988 a b) rfl
theorem p39447 : (c5561 a b) * TCGen.eval a b TCGen.B = (c6469 a b) := tc_inv a b (p39446 a b)
theorem p39448 : (c7379 a b) = (c7383 a b) := tc_sym (p39438 a b)
theorem p39449 : (c7379 a b) * TCGen.eval a b TCGen.B = (c7384 a b) := tc_cong a b (p39448 a b) (p32645 a b) rfl
theorem p39450 : (c7384 a b) * TCGen.eval a b TCGen.b = (c7379 a b) := tc_inv a b (p39449 a b)
theorem p39451 : (c7350 a b) = (c7354 a b) := tc_sym (p39444 a b)
theorem p39452 : (c7350 a b) * TCGen.eval a b TCGen.b = (c7353 a b) := tc_cong a b (p39451 a b) (p32205 a b) rfl
theorem p39453 : (c7353 a b) * TCGen.eval a b TCGen.B = (c7350 a b) := tc_inv a b (p39452 a b)
theorem p39454 : (c2635 a b) * TCGen.eval a b TCGen.B = (c3345 a b) := tc_ded a b [TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.b, TCGen.A] [TCGen.a, TCGen.B] TCGen.B (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p8569 a b)) (p8671 a b)) (p8673 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p824 a b)) (p8585 a b)) (p9885 a b)) (p10812 a b)) rfl
theorem p39455 : (c3345 a b) * TCGen.eval a b TCGen.b = (c2635 a b) := tc_inv a b (p39454 a b)
theorem p39456 : (c5621 a b) * TCGen.eval a b TCGen.a = (c7947 a b) := rfl
theorem p39458 : (c7947 a b) * TCGen.eval a b TCGen.B = (c7948 a b) := rfl
theorem p39460 : (c7948 a b) * TCGen.eval a b TCGen.a = (c7949 a b) := rfl
theorem p39461 : (c7949 a b) * TCGen.eval a b TCGen.A = (c7948 a b) := tc_inv a b (p39460 a b)
theorem p39462 : (c7949 a b) * TCGen.eval a b TCGen.a = (c3030 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.a, TCGen.a, TCGen.B, TCGen.a] [TCGen.b, TCGen.A, TCGen.A, TCGen.b] [TCGen.a, TCGen.a, TCGen.B] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p8569 a b)) (p20955 a b)) (p21953 a b)) (p21951 a b)) (p39456 a b)) (p39458 a b)) (p39460 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p824 a b)) (p8585 a b)) (p9919 a b)) (p9950 a b)) rfl
theorem p39463 : (c3030 a b) * TCGen.eval a b TCGen.A = (c7949 a b) := tc_inv a b (p39462 a b)
theorem p39464 : (c2505 a b) * TCGen.eval a b TCGen.a = (c7950 a b) := rfl
theorem p39465 : (c7950 a b) * TCGen.eval a b TCGen.A = (c2505 a b) := tc_inv a b (p39464 a b)
theorem p39466 : (c7950 a b) * TCGen.eval a b TCGen.b = (c1681 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a, TCGen.b, TCGen.A, TCGen.a, TCGen.a] [TCGen.a, TCGen.B, TCGen.A, TCGen.A, TCGen.a] [TCGen.a, TCGen.a, TCGen.b, TCGen.A] TCGen.b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p8569 a b)) (p20955 a b)) (p9837 a b)) (p9835 a b)) (p9834 a b)) (p20930 a b)) (p8196 a b)) (p8194 a b)) (p8193 a b)) (p39464 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p8569 a b)) (p8671 a b)) (p38314 a b)) (p5205 a b)) (p5204 a b)) rfl
theorem p39467 : (c1681 a b) * TCGen.eval a b TCGen.B = (c7950 a b) := tc_inv a b (p39466 a b)
theorem p39468 : (c5620 a b) * TCGen.eval a b TCGen.a = (c1467 a b) := tc_ded a b [TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a, TCGen.a, TCGen.B, TCGen.A, TCGen.a] [TCGen.a, TCGen.b, TCGen.A, TCGen.A, TCGen.a, TCGen.b] [TCGen.a, TCGen.a, TCGen.B, TCGen.A] TCGen.a (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p8569 a b)) (p20955 a b)) (p21953 a b)) (p24267 a b)) (p24266 a b)) (p21951 a b)) (p21949 a b)) (p21947 a b)) (p21946 a b)) (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_step a b (path_nil a b (c314 a b)) (p8569 a b)) (p8571 a b)) (p30037 a b)) (p30039 a b)) (p30040 a b)) (p9516 a b)) rfl
theorem p39469 : (c5620 a b) = (c1466 a b) := tc_col_i a b (p39468 a b) (p4442 a b) rfl
theorem p39470 : (c1466 a b) = (c5620 a b) := tc_sym (p39469 a b)
theorem p39471 : (c5620 a b) = (c1466 a b) := tc_sym (p39470 a b)
theorem p39472 : (c1466 a b) = (c5620 a b) := tc_sym (p39471 a b)
theorem p39473 : (c4879 a b) = (c5619 a b) := tc_col a b (p39472 a b) (p16716 a b) (p21947 a b)
theorem p39474 : (c5619 a b) = (c4879 a b) := tc_sym (p39473 a b)
theorem p39475 : (c1466 a b) = (c5620 a b) := tc_sym (p39471 a b)
theorem p39476 : (c1469 a b) = (c5621 a b) := tc_col a b (p39475 a b) (p9512 a b) (p21948 a b)
theorem p39477 : (c5621 a b) = (c1469 a b) := tc_sym (p39476 a b)
theorem p39478 : (c4879 a b) = (c5619 a b) := tc_sym (p39474 a b)
theorem p39479 : (c4879 a b) * TCGen.eval a b TCGen.B = (c5618 a b) := tc_cong a b (p39478 a b) (p21945 a b) rfl
theorem p39480 : (c5618 a b) * TCGen.eval a b TCGen.b = (c4879 a b) := tc_inv a b (p39479 a b)
theorem p39481 : (c1469 a b) = (c5621 a b) := tc_sym (p39477 a b)
theorem p39482 : (c2576 a b) = (c7947 a b) := tc_col a b (p39481 a b) (p8430 a b) (p39456 a b)
theorem p39483 : (c7947 a b) = (c2576 a b) := tc_sym (p39482 a b)
theorem p39484 : (c1469 a b) = (c5621 a b) := tc_sym (p39477 a b)
theorem p39485 : (c1585 a b) = (c5622 a b) := tc_col a b (p39484 a b) (p4818 a b) (p21950 a b)
theorem p39486 : (c5622 a b) = (c1585 a b) := tc_sym (p39485 a b)
theorem p39487 : (c2576 a b) = (c7947 a b) := tc_sym (p39483 a b)
theorem p39488 : (c2576 a b) * TCGen.eval a b TCGen.B = (c7948 a b) := tc_cong a b (p39487 a b) (p39458 a b) rfl
theorem p39489 : (c7948 a b) * TCGen.eval a b TCGen.b = (c2576 a b) := tc_inv a b (p39488 a b)
theorem p39490 : (c1585 a b) = (c5622 a b) := tc_sym (p39486 a b)
theorem p39491 : (c1585 a b) * TCGen.eval a b TCGen.A = (c6065 a b) := tc_cong a b (p39490 a b) (p24267 a b) rfl
theorem p39492 : (c6065 a b) * TCGen.eval a b TCGen.a = (c1585 a b) := tc_inv a b (p39491 a b)
theorem p39493 : (c1585 a b) = (c5622 a b) := tc_sym (p39486 a b)
theorem p39494 : (c1584 a b) = (c2626 a b) := tc_col a b (p39493 a b) (p4816 a b) (p21952 a b)
theorem p39495 : (c2626 a b) = (c1584 a b) := tc_sym (p39494 a b)
theorem p39496 : (c1585 a b) = (c5622 a b) := tc_sym (p39486 a b)
theorem p39497 : (c1585 a b) * TCGen.eval a b TCGen.B = (c6252 a b) := tc_cong a b (p39496 a b) (p24780 a b) rfl
theorem p39498 : (c6252 a b) * TCGen.eval a b TCGen.b = (c1585 a b) := tc_inv a b (p39497 a b)
theorem p39499 : (c1584 a b) = (c2626 a b) := tc_sym (p39495 a b)
theorem p39500 : (c1583 a b) = (c894 a b) := tc_col a b (p39499 a b) (p4814 a b) (p8651 a b)
theorem p39501 : (c894 a b) = (c1583 a b) := tc_sym (p39500 a b)

end BurnsideFiniteness.B24
