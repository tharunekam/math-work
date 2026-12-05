import EndpointBase
namespace W386H1FT
open W386Endpoint W40Rules W40Coloring W40Atoms
abbrev a1 : Atom := color 0 1 2
abbrev a2 : Atom := color 0 1 3
abbrev a3 : Atom := color 0 1 4
abbrev a4 : Atom := color 0 1 5
abbrev a6 : Atom := color 0 1 7
abbrev a7 : Atom := color 0 1 8
abbrev a15 : Atom := color 0 2 3
abbrev a16 : Atom := color 0 2 4
abbrev a17 : Atom := color 0 2 5
abbrev a19 : Atom := color 0 2 7
abbrev a20 : Atom := color 0 2 8
abbrev a28 : Atom := color 0 3 4
abbrev a29 : Atom := color 0 3 5
abbrev a30 : Atom := color 0 3 6
abbrev a40 : Atom := color 0 4 5
abbrev a41 : Atom := color 0 4 6
abbrev a42 : Atom := color 0 4 7
abbrev a43 : Atom := color 0 4 8
abbrev a44 : Atom := color 0 4 9
abbrev a51 : Atom := color 0 5 6
abbrev a52 : Atom := color 0 5 7
abbrev a53 : Atom := color 0 5 8
abbrev a54 : Atom := color 0 5 9
abbrev a70 : Atom := color 0 7 8
abbrev a78 : Atom := color 0 8 9
abbrev a79 : Atom := color 0 8 10
abbrev a106 : Atom := color 1 2 3
abbrev a107 : Atom := color 1 2 4
abbrev a108 : Atom := color 1 2 5
abbrev a109 : Atom := color 1 2 6
abbrev a110 : Atom := color 1 2 7
abbrev a111 : Atom := color 1 2 8
abbrev a112 : Atom := color 1 2 9
abbrev a113 : Atom := color 1 2 10
abbrev a116 : Atom := color 1 2 13
abbrev a119 : Atom := color 1 3 4
abbrev a120 : Atom := color 1 3 5
abbrev a121 : Atom := color 1 3 6
abbrev a122 : Atom := color 1 3 7
abbrev a123 : Atom := color 1 3 8
abbrev a124 : Atom := color 1 3 9
abbrev a125 : Atom := color 1 3 10
abbrev a131 : Atom := color 1 4 5
abbrev a132 : Atom := color 1 4 6
abbrev a133 : Atom := color 1 4 7
abbrev a134 : Atom := color 1 4 8
abbrev a135 : Atom := color 1 4 9
abbrev a136 : Atom := color 1 4 10
abbrev a139 : Atom := color 1 4 13
abbrev a142 : Atom := color 1 5 6
abbrev a143 : Atom := color 1 5 7
abbrev a144 : Atom := color 1 5 8
abbrev a146 : Atom := color 1 5 10
abbrev a149 : Atom := color 1 5 13
abbrev a161 : Atom := color 1 7 8
abbrev a162 : Atom := color 1 7 9
abbrev a166 : Atom := color 1 7 13
abbrev a169 : Atom := color 1 8 9
abbrev a170 : Atom := color 1 8 10
abbrev a171 : Atom := color 1 8 11
abbrev a173 : Atom := color 1 8 13
abbrev a197 : Atom := color 2 3 4
abbrev a198 : Atom := color 2 3 5
abbrev a199 : Atom := color 2 3 6
abbrev a200 : Atom := color 2 3 7
abbrev a201 : Atom := color 2 3 8
abbrev a202 : Atom := color 2 3 9
abbrev a203 : Atom := color 2 3 10
abbrev a204 : Atom := color 2 3 11
abbrev a205 : Atom := color 2 3 12
abbrev a209 : Atom := color 2 4 5
abbrev a210 : Atom := color 2 4 6
abbrev a211 : Atom := color 2 4 7
abbrev a212 : Atom := color 2 4 8
abbrev a213 : Atom := color 2 4 9
abbrev a214 : Atom := color 2 4 10
abbrev a215 : Atom := color 2 4 11
abbrev a217 : Atom := color 2 4 13
abbrev a218 : Atom := color 2 4 14
abbrev a220 : Atom := color 2 5 6
abbrev a221 : Atom := color 2 5 7
abbrev a222 : Atom := color 2 5 8
abbrev a223 : Atom := color 2 5 9
abbrev a224 : Atom := color 2 5 10
abbrev a225 : Atom := color 2 5 11
abbrev a226 : Atom := color 2 5 12
abbrev a227 : Atom := color 2 5 13
abbrev a228 : Atom := color 2 5 14
abbrev a230 : Atom := color 2 6 7
abbrev a231 : Atom := color 2 6 8
abbrev a232 : Atom := color 2 6 9
abbrev a233 : Atom := color 2 6 10
abbrev a234 : Atom := color 2 6 11
abbrev a235 : Atom := color 2 6 12
abbrev a239 : Atom := color 2 7 8
abbrev a240 : Atom := color 2 7 9
abbrev a241 : Atom := color 2 7 10
abbrev a242 : Atom := color 2 7 11
abbrev a244 : Atom := color 2 7 13
abbrev a245 : Atom := color 2 7 14
abbrev a247 : Atom := color 2 8 9
abbrev a248 : Atom := color 2 8 10
abbrev a249 : Atom := color 2 8 11
abbrev a251 : Atom := color 2 8 13
abbrev a252 : Atom := color 2 8 14
abbrev a254 : Atom := color 2 9 10
abbrev a255 : Atom := color 2 9 11
abbrev a260 : Atom := color 2 10 11
abbrev a272 : Atom := color 2 13 14
abbrev a275 : Atom := color 3 4 5
abbrev a276 : Atom := color 3 4 6
abbrev a277 : Atom := color 3 4 7
abbrev a278 : Atom := color 3 4 8
abbrev a279 : Atom := color 3 4 9
abbrev a280 : Atom := color 3 4 10
abbrev a281 : Atom := color 3 4 11
abbrev a282 : Atom := color 3 4 12
abbrev a283 : Atom := color 3 4 13
abbrev a284 : Atom := color 3 4 14
abbrev a285 : Atom := color 3 4 15
abbrev a286 : Atom := color 3 5 6
abbrev a287 : Atom := color 3 5 7
abbrev a288 : Atom := color 3 5 8
abbrev a289 : Atom := color 3 5 9
abbrev a290 : Atom := color 3 5 10
abbrev a291 : Atom := color 3 5 11
abbrev a292 : Atom := color 3 5 12
abbrev a296 : Atom := color 3 6 7
abbrev a297 : Atom := color 3 6 8
abbrev a298 : Atom := color 3 6 9
abbrev a299 : Atom := color 3 6 10
abbrev a300 : Atom := color 3 6 11
abbrev a301 : Atom := color 3 6 12
abbrev a305 : Atom := color 3 7 8
abbrev a306 : Atom := color 3 7 9
abbrev a307 : Atom := color 3 7 10
abbrev a308 : Atom := color 3 7 11
abbrev a313 : Atom := color 3 8 9
abbrev a314 : Atom := color 3 8 10
abbrev a317 : Atom := color 3 8 13
abbrev a320 : Atom := color 3 9 10
abbrev a321 : Atom := color 3 9 11
abbrev a326 : Atom := color 3 10 11
abbrev a327 : Atom := color 3 10 12
abbrev a331 : Atom := color 3 11 12
abbrev a335 : Atom := color 3 12 13
abbrev a341 : Atom := color 4 5 6
abbrev a342 : Atom := color 4 5 7
abbrev a343 : Atom := color 4 5 8
abbrev a344 : Atom := color 4 5 9
abbrev a345 : Atom := color 4 5 10
abbrev a346 : Atom := color 4 5 11
abbrev a347 : Atom := color 4 5 12
abbrev a348 : Atom := color 4 5 13
abbrev a349 : Atom := color 4 5 14
abbrev a350 : Atom := color 4 5 15
abbrev a351 : Atom := color 4 6 7
abbrev a352 : Atom := color 4 6 8
abbrev a353 : Atom := color 4 6 9
abbrev a354 : Atom := color 4 6 10
abbrev a355 : Atom := color 4 6 11
abbrev a356 : Atom := color 4 6 12
abbrev a360 : Atom := color 4 7 8
abbrev a361 : Atom := color 4 7 9
abbrev a362 : Atom := color 4 7 10
abbrev a363 : Atom := color 4 7 11
abbrev a365 : Atom := color 4 7 13
abbrev a366 : Atom := color 4 7 14
abbrev a367 : Atom := color 4 7 15
abbrev a368 : Atom := color 4 8 9
abbrev a369 : Atom := color 4 8 10
abbrev a370 : Atom := color 4 8 11
abbrev a371 : Atom := color 4 8 12
abbrev a372 : Atom := color 4 8 13
abbrev a373 : Atom := color 4 8 14
abbrev a374 : Atom := color 4 8 15
abbrev a375 : Atom := color 4 9 10
abbrev a376 : Atom := color 4 9 11
abbrev a377 : Atom := color 4 9 12
abbrev a378 : Atom := color 4 9 13
abbrev a381 : Atom := color 4 10 11
abbrev a382 : Atom := color 4 10 12
abbrev a383 : Atom := color 4 10 13
abbrev a386 : Atom := color 4 11 12
abbrev a387 : Atom := color 4 11 13
abbrev a390 : Atom := color 4 12 13
abbrev a393 : Atom := color 4 13 14
abbrev a394 : Atom := color 4 13 15
abbrev a395 : Atom := color 4 14 15
abbrev a396 : Atom := color 5 6 7
abbrev a397 : Atom := color 5 6 8
abbrev a398 : Atom := color 5 6 9
abbrev a399 : Atom := color 5 6 10
abbrev a400 : Atom := color 5 6 11
abbrev a401 : Atom := color 5 6 12
abbrev a405 : Atom := color 5 7 8
abbrev a406 : Atom := color 5 7 9
abbrev a407 : Atom := color 5 7 10
abbrev a408 : Atom := color 5 7 11
abbrev a409 : Atom := color 5 7 12
abbrev a410 : Atom := color 5 7 13
abbrev a411 : Atom := color 5 7 14
abbrev a412 : Atom := color 5 7 15
abbrev a413 : Atom := color 5 8 9
abbrev a414 : Atom := color 5 8 10
abbrev a415 : Atom := color 5 8 11
abbrev a416 : Atom := color 5 8 12
abbrev a417 : Atom := color 5 8 13
abbrev a418 : Atom := color 5 8 14
abbrev a419 : Atom := color 5 8 15
abbrev a420 : Atom := color 5 9 10
abbrev a421 : Atom := color 5 9 11
abbrev a422 : Atom := color 5 9 12
abbrev a423 : Atom := color 5 9 13
abbrev a426 : Atom := color 5 10 11
abbrev a427 : Atom := color 5 10 12
abbrev a428 : Atom := color 5 10 13
abbrev a431 : Atom := color 5 11 12
abbrev a432 : Atom := color 5 11 13
abbrev a435 : Atom := color 5 12 13
abbrev a436 : Atom := color 5 12 14
abbrev a438 : Atom := color 5 13 14
abbrev a439 : Atom := color 5 13 15
abbrev a440 : Atom := color 5 14 15
abbrev a441 : Atom := color 6 7 8
abbrev a442 : Atom := color 6 7 9
abbrev a443 : Atom := color 6 7 10
abbrev a444 : Atom := color 6 7 11
abbrev a445 : Atom := color 6 7 12
abbrev a446 : Atom := color 6 7 13
abbrev a450 : Atom := color 6 8 10
abbrev a452 : Atom := color 6 8 12
abbrev a453 : Atom := color 6 8 13
abbrev a456 : Atom := color 6 9 10
abbrev a457 : Atom := color 6 9 11
abbrev a458 : Atom := color 6 9 12
abbrev a459 : Atom := color 6 9 13
abbrev a462 : Atom := color 6 10 11
abbrev a463 : Atom := color 6 10 12
abbrev a464 : Atom := color 6 10 13
abbrev a467 : Atom := color 6 11 12
abbrev a468 : Atom := color 6 11 13
abbrev a469 : Atom := color 6 11 14
abbrev a471 : Atom := color 6 12 13
abbrev a472 : Atom := color 6 12 14
abbrev a477 : Atom := color 7 8 9
abbrev a478 : Atom := color 7 8 10
abbrev a479 : Atom := color 7 8 11
abbrev a480 : Atom := color 7 8 12
abbrev a481 : Atom := color 7 8 13
abbrev a482 : Atom := color 7 8 14
abbrev a483 : Atom := color 7 8 15
abbrev a484 : Atom := color 7 9 10
abbrev a485 : Atom := color 7 9 11
abbrev a486 : Atom := color 7 9 12
abbrev a487 : Atom := color 7 9 13
abbrev a490 : Atom := color 7 10 11
abbrev a491 : Atom := color 7 10 12
abbrev a492 : Atom := color 7 10 13
abbrev a495 : Atom := color 7 11 12
abbrev a496 : Atom := color 7 11 13
abbrev a497 : Atom := color 7 11 14
abbrev a500 : Atom := color 7 12 14
abbrev a502 : Atom := color 7 13 14
abbrev a503 : Atom := color 7 13 15
abbrev a504 : Atom := color 7 14 15
abbrev a505 : Atom := color 8 9 10
abbrev a506 : Atom := color 8 9 11
abbrev a507 : Atom := color 8 9 12
abbrev a511 : Atom := color 8 10 11
abbrev a512 : Atom := color 8 10 12
abbrev a513 : Atom := color 8 10 13
abbrev a516 : Atom := color 8 11 12
abbrev a517 : Atom := color 8 11 13
abbrev a520 : Atom := color 8 12 13
abbrev a521 : Atom := color 8 12 14
abbrev a523 : Atom := color 8 13 14
abbrev a524 : Atom := color 8 13 15
abbrev a525 : Atom := color 8 14 15
abbrev a526 : Atom := color 9 10 11
abbrev a527 : Atom := color 9 10 12
abbrev a528 : Atom := color 9 10 13
abbrev a531 : Atom := color 9 11 12
abbrev a532 : Atom := color 9 11 13
abbrev a533 : Atom := color 9 11 14
abbrev a534 : Atom := color 9 11 15
abbrev a535 : Atom := color 9 12 13
abbrev a536 : Atom := color 9 12 14
abbrev a538 : Atom := color 9 13 14
abbrev a541 : Atom := color 10 11 12
abbrev a542 : Atom := color 10 11 13
abbrev a545 : Atom := color 10 12 13
abbrev a546 : Atom := color 10 12 14
abbrev a547 : Atom := color 10 12 15
abbrev a548 : Atom := color 10 13 14
abbrev a549 : Atom := color 10 13 15
abbrev a551 : Atom := color 11 12 13
abbrev a552 : Atom := color 11 12 14
abbrev a553 : Atom := color 11 12 15
abbrev a554 : Atom := color 11 13 14
abbrev a556 : Atom := color 11 14 15
abbrev a557 : Atom := color 12 13 14
abbrev a559 : Atom := color 12 14 15
abbrev a560 : Atom := color 13 14 15
abbrev a565 : Atom := auxiliary 1 0 5
abbrev a567 : Atom := auxiliary 1 0 7
abbrev a568 : Atom := auxiliary 1 0 8
abbrev a569 : Atom := auxiliary 1 0 9
abbrev a570 : Atom := auxiliary 1 0 10
abbrev a581 : Atom := auxiliary 1 1 7
abbrev a582 : Atom := auxiliary 1 1 8
abbrev a583 : Atom := auxiliary 1 1 9
abbrev a584 : Atom := auxiliary 1 1 10
abbrev a585 : Atom := auxiliary 1 1 11
abbrev a587 : Atom := auxiliary 1 1 13
abbrev a594 : Atom := auxiliary 1 2 7
abbrev a595 : Atom := auxiliary 1 2 8
abbrev a596 : Atom := auxiliary 1 2 9
abbrev a597 : Atom := auxiliary 1 2 10
abbrev a598 : Atom := auxiliary 1 2 11
abbrev a600 : Atom := auxiliary 1 2 13
abbrev a601 : Atom := auxiliary 1 2 14
abbrev a609 : Atom := auxiliary 1 3 10
abbrev a612 : Atom := auxiliary 1 3 13
abbrev a613 : Atom := auxiliary 1 3 14
abbrev a614 : Atom := auxiliary 1 3 15
abbrev a620 : Atom := auxiliary 1 4 10
abbrev a621 : Atom := auxiliary 1 4 11
abbrev a623 : Atom := auxiliary 1 4 13
abbrev a624 : Atom := auxiliary 1 4 14
abbrev a625 : Atom := auxiliary 1 4 15
abbrev a633 : Atom := auxiliary 1 5 13
abbrev a634 : Atom := auxiliary 1 5 14
abbrev a635 : Atom := auxiliary 1 5 15
abbrev a642 : Atom := auxiliary 1 6 13
abbrev a650 : Atom := auxiliary 1 7 13
abbrev a651 : Atom := auxiliary 1 7 14
abbrev a652 : Atom := auxiliary 1 7 15
abbrev a657 : Atom := auxiliary 1 8 13
abbrev a658 : Atom := auxiliary 1 8 14
abbrev a659 : Atom := auxiliary 1 8 15
abbrev a685 : Atom := auxiliary 2 0 5
abbrev a686 : Atom := auxiliary 2 0 6
abbrev a687 : Atom := auxiliary 2 0 7
abbrev a689 : Atom := auxiliary 2 0 9
abbrev a690 : Atom := auxiliary 2 0 10
abbrev a700 : Atom := auxiliary 2 1 6
abbrev a701 : Atom := auxiliary 2 1 7
abbrev a703 : Atom := auxiliary 2 1 9
abbrev a704 : Atom := auxiliary 2 1 10
abbrev a705 : Atom := auxiliary 2 1 11
abbrev a714 : Atom := auxiliary 2 2 7
abbrev a716 : Atom := auxiliary 2 2 9
abbrev a717 : Atom := auxiliary 2 2 10
abbrev a718 : Atom := auxiliary 2 2 11
abbrev a719 : Atom := auxiliary 2 2 12
abbrev a720 : Atom := auxiliary 2 2 13
abbrev a728 : Atom := auxiliary 2 3 9
abbrev a729 : Atom := auxiliary 2 3 10
abbrev a730 : Atom := auxiliary 2 3 11
abbrev a731 : Atom := auxiliary 2 3 12
abbrev a732 : Atom := auxiliary 2 3 13
abbrev a739 : Atom := auxiliary 2 4 9
abbrev a740 : Atom := auxiliary 2 4 10
abbrev a741 : Atom := auxiliary 2 4 11
abbrev a742 : Atom := auxiliary 2 4 12
abbrev a743 : Atom := auxiliary 2 4 13
abbrev a744 : Atom := auxiliary 2 4 14
abbrev a750 : Atom := auxiliary 2 5 10
abbrev a751 : Atom := auxiliary 2 5 11
abbrev a752 : Atom := auxiliary 2 5 12
abbrev a753 : Atom := auxiliary 2 5 13
abbrev a754 : Atom := auxiliary 2 5 14
abbrev a755 : Atom := auxiliary 2 5 15
abbrev a760 : Atom := auxiliary 2 6 11
abbrev a762 : Atom := auxiliary 2 6 13
abbrev a763 : Atom := auxiliary 2 6 14
abbrev a776 : Atom := auxiliary 2 8 12
abbrev a778 : Atom := auxiliary 2 8 14
abbrev a779 : Atom := auxiliary 2 8 15
abbrev a784 : Atom := auxiliary 2 9 14
abbrev a785 : Atom := auxiliary 2 9 15
abbrev a790 : Atom := auxiliary 2 10 15
abbrev a805 : Atom := auxiliary 3 0 5
abbrev a806 : Atom := auxiliary 3 0 6
abbrev a807 : Atom := auxiliary 3 0 7
abbrev a809 : Atom := auxiliary 3 0 9
abbrev a810 : Atom := auxiliary 3 0 10
abbrev a820 : Atom := auxiliary 3 1 6
abbrev a821 : Atom := auxiliary 3 1 7
abbrev a823 : Atom := auxiliary 3 1 9
abbrev a824 : Atom := auxiliary 3 1 10
abbrev a825 : Atom := auxiliary 3 1 11
abbrev a834 : Atom := auxiliary 3 2 7
abbrev a836 : Atom := auxiliary 3 2 9
abbrev a837 : Atom := auxiliary 3 2 10
abbrev a838 : Atom := auxiliary 3 2 11
abbrev a839 : Atom := auxiliary 3 2 12
abbrev a840 : Atom := auxiliary 3 2 13
abbrev a848 : Atom := auxiliary 3 3 9
abbrev a849 : Atom := auxiliary 3 3 10
abbrev a850 : Atom := auxiliary 3 3 11
abbrev a851 : Atom := auxiliary 3 3 12
abbrev a852 : Atom := auxiliary 3 3 13
abbrev a859 : Atom := auxiliary 3 4 9
abbrev a860 : Atom := auxiliary 3 4 10
abbrev a861 : Atom := auxiliary 3 4 11
abbrev a862 : Atom := auxiliary 3 4 12
abbrev a863 : Atom := auxiliary 3 4 13
abbrev a864 : Atom := auxiliary 3 4 14
abbrev a870 : Atom := auxiliary 3 5 10
abbrev a871 : Atom := auxiliary 3 5 11
abbrev a872 : Atom := auxiliary 3 5 12
abbrev a873 : Atom := auxiliary 3 5 13
abbrev a874 : Atom := auxiliary 3 5 14
abbrev a875 : Atom := auxiliary 3 5 15
abbrev a880 : Atom := auxiliary 3 6 11
abbrev a882 : Atom := auxiliary 3 6 13
abbrev a883 : Atom := auxiliary 3 6 14
abbrev a896 : Atom := auxiliary 3 8 12
abbrev a898 : Atom := auxiliary 3 8 14
abbrev a899 : Atom := auxiliary 3 8 15
abbrev a904 : Atom := auxiliary 3 9 14
abbrev a905 : Atom := auxiliary 3 9 15
abbrev a910 : Atom := auxiliary 3 10 15
abbrev a925 : Atom := auxiliary 4 0 5
abbrev a927 : Atom := auxiliary 4 0 7
abbrev a928 : Atom := auxiliary 4 0 8
abbrev a929 : Atom := auxiliary 4 0 9
abbrev a930 : Atom := auxiliary 4 0 10
abbrev a941 : Atom := auxiliary 4 1 7
abbrev a942 : Atom := auxiliary 4 1 8
abbrev a943 : Atom := auxiliary 4 1 9
abbrev a944 : Atom := auxiliary 4 1 10
abbrev a945 : Atom := auxiliary 4 1 11
abbrev a947 : Atom := auxiliary 4 1 13
abbrev a954 : Atom := auxiliary 4 2 7
abbrev a955 : Atom := auxiliary 4 2 8
abbrev a956 : Atom := auxiliary 4 2 9
abbrev a957 : Atom := auxiliary 4 2 10
abbrev a958 : Atom := auxiliary 4 2 11
abbrev a960 : Atom := auxiliary 4 2 13
abbrev a961 : Atom := auxiliary 4 2 14
abbrev a969 : Atom := auxiliary 4 3 10
abbrev a972 : Atom := auxiliary 4 3 13
abbrev a973 : Atom := auxiliary 4 3 14
abbrev a974 : Atom := auxiliary 4 3 15
abbrev a980 : Atom := auxiliary 4 4 10
abbrev a981 : Atom := auxiliary 4 4 11
abbrev a983 : Atom := auxiliary 4 4 13
abbrev a984 : Atom := auxiliary 4 4 14
abbrev a985 : Atom := auxiliary 4 4 15
abbrev a993 : Atom := auxiliary 4 5 13
abbrev a994 : Atom := auxiliary 4 5 14
abbrev a995 : Atom := auxiliary 4 5 15
abbrev a1002 : Atom := auxiliary 4 6 13
abbrev a1010 : Atom := auxiliary 4 7 13
abbrev a1011 : Atom := auxiliary 4 7 14
abbrev a1012 : Atom := auxiliary 4 7 15
abbrev a1017 : Atom := auxiliary 4 8 13
abbrev a1018 : Atom := auxiliary 4 8 14
abbrev a1019 : Atom := auxiliary 4 8 15
def units : List W40Rules.Unit := [((6,7,8),true),((7,8,9),true),((2,3,4),false),((11,12,13),false),((4,6,8),false),((7,9,11),true)]
variable {v : Atom → Bool}
theorem s2 (h : Rules v units) : v a1 = true → v a2 = false → v a15 = true → False := h (.packet 0 1 2 3 0 true) (by decide)
theorem s3 (h : Rules v units) : v a1 = false → v a2 = true → v a106 = false → False := h (.packet 0 1 2 3 1 false) (by decide)
theorem s4 (h : Rules v units) : v a1 = true → v a2 = false → v a106 = true → False := h (.packet 0 1 2 3 1 true) (by decide)
theorem s9 (h : Rules v units) : v a1 = false → v a3 = true → v a16 = false → False := h (.packet 0 1 2 4 0 false) (by decide)
theorem s10 (h : Rules v units) : v a1 = true → v a3 = false → v a16 = true → False := h (.packet 0 1 2 4 0 true) (by decide)
theorem s11 (h : Rules v units) : v a1 = false → v a3 = true → v a107 = false → False := h (.packet 0 1 2 4 1 false) (by decide)
theorem s12 (h : Rules v units) : v a1 = true → v a3 = false → v a107 = true → False := h (.packet 0 1 2 4 1 true) (by decide)
theorem s13 (h : Rules v units) : v a1 = false → v a16 = true → v a107 = false → False := h (.packet 0 1 2 4 2 false) (by decide)
theorem s107 (h : Rules v units) : v a2 = false → v a3 = true → v a119 = false → False := h (.packet 0 1 3 4 1 false) (by decide)
theorem s116 (h : Rules v units) : v a2 = true → v a4 = false → v a120 = true → False := h (.packet 0 1 3 5 1 true) (by decide)
theorem s217 (h : Rules v units) : v a3 = false → v a6 = true → v a42 = false → False := h (.packet 0 1 4 7 0 false) (by decide)
theorem s227 (h : Rules v units) : v a3 = false → v a7 = true → v a134 = false → False := h (.packet 0 1 4 8 1 false) (by decide)
theorem s443 (h : Rules v units) : v a6 = false → v a7 = true → v a161 = false → False := h (.packet 0 1 7 8 1 false) (by decide)
theorem s740 (h : Rules v units) : v a15 = true → v a17 = false → v a198 = true → False := h (.packet 0 2 3 5 1 true) (by decide)
theorem s843 (h : Rules v units) : v a16 = false → v a19 = true → v a211 = false → False := h (.packet 0 2 4 7 1 false) (by decide)
theorem s922 (h : Rules v units) : v a17 = true → v a19 = false → v a52 = true → False := h (.packet 0 2 5 7 0 true) (by decide)
theorem s1067 (h : Rules v units) : v a19 = false → v a20 = true → v a239 = false → False := h (.packet 0 2 7 8 1 false) (by decide)
theorem s1899 (h : Rules v units) : v a40 = false → v a43 = true → v a343 = false → False := h (.packet 0 4 5 8 1 false) (by decide)
theorem s2035 (h : Rules v units) : v a42 = false → v a43 = true → v a360 = false → False := h (.packet 0 4 7 8 1 false) (by decide)
theorem s2043 (h : Rules v units) : v a42 = false → v a44 = true → v a361 = false → False := h (.packet 0 4 7 9 1 false) (by decide)
theorem s2395 (h : Rules v units) : v a52 = false → v a53 = true → v a405 = false → False := h (.packet 0 5 7 8 1 false) (by decide)
theorem s2403 (h : Rules v units) : v a52 = false → v a54 = true → v a406 = false → False := h (.packet 0 5 7 9 1 false) (by decide)
theorem s3643 (h : Rules v units) : v a106 = false → v a107 = true → v a197 = false → False := h (.packet 1 2 3 4 1 false) (by decide)
theorem s3645 (h : Rules v units) : v a106 = false → v a119 = true → v a197 = false → False := h (.packet 1 2 3 4 2 false) (by decide)
theorem s3647 (h : Rules v units) : v a107 = false → v a119 = true → v a197 = false → False := h (.packet 1 2 3 4 3 false) (by decide)
theorem s3654 (h : Rules v units) : v a106 = true → v a120 = false → v a198 = true → False := h (.packet 1 2 3 5 2 true) (by decide)
theorem s3739 (h : Rules v units) : v a107 = false → v a108 = true → v a209 = false → False := h (.packet 1 2 4 5 1 false) (by decide)
theorem s3745 (h : Rules v units) : v a107 = false → v a109 = true → v a132 = false → False := h (.packet 1 2 4 6 0 false) (by decide)
theorem s3753 (h : Rules v units) : v a107 = false → v a110 = true → v a133 = false → False := h (.packet 1 2 4 7 0 false) (by decide)
theorem s3755 (h : Rules v units) : v a107 = false → v a110 = true → v a211 = false → False := h (.packet 1 2 4 7 1 false) (by decide)
theorem s3765 (h : Rules v units) : v a107 = false → v a134 = true → v a212 = false → False := h (.packet 1 2 4 8 2 false) (by decide)
theorem s3833 (h : Rules v units) : v a108 = false → v a110 = true → v a143 = false → False := h (.packet 1 2 5 7 0 false) (by decide)
theorem s3835 (h : Rules v units) : v a108 = false → v a110 = true → v a221 = false → False := h (.packet 1 2 5 7 1 false) (by decide)
theorem s3843 (h : Rules v units) : v a108 = false → v a111 = true → v a222 = false → False := h (.packet 1 2 5 8 1 false) (by decide)
theorem s3845 (h : Rules v units) : v a108 = false → v a144 = true → v a222 = false → False := h (.packet 1 2 5 8 2 false) (by decide)
theorem s3983 (h : Rules v units) : v a111 = false → v a161 = true → v a239 = false → False := h (.packet 1 2 7 8 3 false) (by decide)
theorem s4019 (h : Rules v units) : v a110 = false → v a116 = true → v a244 = false → False := h (.packet 1 2 7 13 1 false) (by decide)
theorem s4100 (h : Rules v units) : v a112 = true → v a113 = false → v a254 = true → False := h (.packet 1 2 9 10 1 true) (by decide)
theorem s4361 (h : Rules v units) : v a120 = false → v a122 = true → v a143 = false → False := h (.packet 1 3 5 7 0 false) (by decide)
theorem s4385 (h : Rules v units) : v a120 = false → v a125 = true → v a146 = false → False := h (.packet 1 3 5 10 0 false) (by decide)
theorem s4628 (h : Rules v units) : v a124 = true → v a125 = false → v a320 = true → False := h (.packet 1 3 9 10 1 true) (by decide)
theorem s4801 (h : Rules v units) : v a131 = false → v a133 = true → v a143 = false → False := h (.packet 1 4 5 7 0 false) (by decide)
theorem s4803 (h : Rules v units) : v a131 = false → v a133 = true → v a342 = false → False := h (.packet 1 4 5 7 1 false) (by decide)
theorem s4811 (h : Rules v units) : v a131 = false → v a134 = true → v a343 = false → False := h (.packet 1 4 5 8 1 false) (by decide)
theorem s5403 (h : Rules v units) : v a144 = false → v a149 = true → v a417 = false → False := h (.packet 1 5 8 13 1 false) (by decide)
theorem s5915 (h : Rules v units) : v a161 = false → v a166 = true → v a481 = false → False := h (.packet 1 7 8 13 1 false) (by decide)
theorem s6553 (h : Rules v units) : v a197 = false → v a198 = true → v a209 = false → False := h (.packet 2 3 4 5 0 false) (by decide)
theorem s6555 (h : Rules v units) : v a197 = false → v a198 = true → v a275 = false → False := h (.packet 2 3 4 5 1 false) (by decide)
theorem s6557 (h : Rules v units) : v a197 = false → v a209 = true → v a275 = false → False := h (.packet 2 3 4 5 2 false) (by decide)
theorem s6561 (h : Rules v units) : v a197 = false → v a199 = true → v a210 = false → False := h (.packet 2 3 4 6 0 false) (by decide)
theorem s6563 (h : Rules v units) : v a197 = false → v a199 = true → v a276 = false → False := h (.packet 2 3 4 6 1 false) (by decide)
theorem s6565 (h : Rules v units) : v a197 = false → v a210 = true → v a276 = false → False := h (.packet 2 3 4 6 2 false) (by decide)
theorem s6569 (h : Rules v units) : v a197 = false → v a200 = true → v a211 = false → False := h (.packet 2 3 4 7 0 false) (by decide)
theorem s6581 (h : Rules v units) : v a197 = false → v a212 = true → v a278 = false → False := h (.packet 2 3 4 8 2 false) (by decide)
theorem s6589 (h : Rules v units) : v a197 = false → v a213 = true → v a279 = false → False := h (.packet 2 3 4 9 2 false) (by decide)
theorem s6593 (h : Rules v units) : v a197 = false → v a203 = true → v a214 = false → False := h (.packet 2 3 4 10 0 false) (by decide)
theorem s6641 (h : Rules v units) : v a198 = false → v a199 = true → v a220 = false → False := h (.packet 2 3 5 6 0 false) (by decide)
theorem s6648 (h : Rules v units) : v a199 = true → v a220 = false → v a286 = true → False := h (.packet 2 3 5 6 3 true) (by decide)
theorem s6649 (h : Rules v units) : v a198 = false → v a200 = true → v a221 = false → False := h (.packet 2 3 5 7 0 false) (by decide)
theorem s6652 (h : Rules v units) : v a198 = true → v a200 = false → v a287 = true → False := h (.packet 2 3 5 7 1 true) (by decide)
theorem s6673 (h : Rules v units) : v a198 = false → v a203 = true → v a224 = false → False := h (.packet 2 3 5 10 0 false) (by decide)
theorem s6678 (h : Rules v units) : v a198 = true → v a224 = false → v a290 = true → False := h (.packet 2 3 5 10 2 true) (by decide)
theorem s6686 (h : Rules v units) : v a198 = true → v a225 = false → v a291 = true → False := h (.packet 2 3 5 11 2 true) (by decide)
theorem s6694 (h : Rules v units) : v a198 = true → v a226 = false → v a292 = true → False := h (.packet 2 3 5 12 2 true) (by decide)
theorem s6750 (h : Rules v units) : v a199 = true → v a233 = false → v a299 = true → False := h (.packet 2 3 6 10 2 true) (by decide)
theorem s6799 (h : Rules v units) : v a201 = false → v a239 = true → v a305 = false → False := h (.packet 2 3 7 8 3 false) (by decide)
theorem s6916 (h : Rules v units) : v a202 = true → v a203 = false → v a320 = true → False := h (.packet 2 3 9 10 1 true) (by decide)
theorem s7086 (h : Rules v units) : v a209 = true → v a220 = false → v a341 = true → False := h (.packet 2 4 5 6 2 true) (by decide)
theorem s7088 (h : Rules v units) : v a210 = true → v a220 = false → v a341 = true → False := h (.packet 2 4 5 6 3 true) (by decide)
theorem s7091 (h : Rules v units) : v a209 = false → v a211 = true → v a342 = false → False := h (.packet 2 4 5 7 1 false) (by decide)
theorem s7096 (h : Rules v units) : v a211 = true → v a221 = false → v a342 = true → False := h (.packet 2 4 5 7 3 true) (by decide)
theorem s7103 (h : Rules v units) : v a212 = false → v a222 = true → v a343 = false → False := h (.packet 2 4 5 8 3 false) (by decide)
theorem s7105 (h : Rules v units) : v a209 = false → v a213 = true → v a223 = false → False := h (.packet 2 4 5 9 0 false) (by decide)
theorem s7126 (h : Rules v units) : v a209 = true → v a225 = false → v a346 = true → False := h (.packet 2 4 5 11 2 true) (by decide)
theorem s7161 (h : Rules v units) : v a210 = false → v a211 = true → v a230 = false → False := h (.packet 2 4 6 7 0 false) (by decide)
theorem s7198 (h : Rules v units) : v a210 = true → v a234 = false → v a355 = true → False := h (.packet 2 4 6 11 2 true) (by decide)
theorem s7206 (h : Rules v units) : v a210 = true → v a235 = false → v a356 = true → False := h (.packet 2 4 6 12 2 true) (by decide)
theorem s7239 (h : Rules v units) : v a212 = false → v a239 = true → v a360 = false → False := h (.packet 2 4 7 8 3 false) (by decide)
theorem s7243 (h : Rules v units) : v a211 = false → v a213 = true → v a361 = false → False := h (.packet 2 4 7 9 1 false) (by decide)
theorem s7245 (h : Rules v units) : v a211 = false → v a240 = true → v a361 = false → False := h (.packet 2 4 7 9 2 false) (by decide)
theorem s7247 (h : Rules v units) : v a213 = false → v a240 = true → v a361 = false → False := h (.packet 2 4 7 9 3 false) (by decide)
theorem s7254 (h : Rules v units) : v a211 = true → v a241 = false → v a362 = true → False := h (.packet 2 4 7 10 2 true) (by decide)
theorem s7277 (h : Rules v units) : v a211 = false → v a244 = true → v a365 = false → False := h (.packet 2 4 7 13 2 false) (by decide)
theorem s7333 (h : Rules v units) : v a212 = false → v a251 = true → v a372 = false → False := h (.packet 2 4 8 13 2 false) (by decide)
theorem s7356 (h : Rules v units) : v a213 = true → v a214 = false → v a375 = true → False := h (.packet 2 4 9 10 1 true) (by decide)
theorem s7558 (h : Rules v units) : v a220 = true → v a234 = false → v a400 = true → False := h (.packet 2 5 6 11 2 true) (by decide)
theorem s7601 (h : Rules v units) : v a221 = false → v a223 = true → v a240 = false → False := h (.packet 2 5 7 9 0 false) (by decide)
theorem s7605 (h : Rules v units) : v a221 = false → v a240 = true → v a406 = false → False := h (.packet 2 5 7 9 2 false) (by decide)
theorem s7607 (h : Rules v units) : v a223 = false → v a240 = true → v a406 = false → False := h (.packet 2 5 7 9 3 false) (by decide)
theorem s7714 (h : Rules v units) : v a223 = true → v a224 = false → v a254 = true → False := h (.packet 2 5 9 10 0 true) (by decide)
theorem s8004 (h : Rules v units) : v a232 = true → v a233 = false → v a456 = true → False := h (.packet 2 6 9 10 1 true) (by decide)
theorem s8012 (h : Rules v units) : v a232 = true → v a234 = false → v a457 = true → False := h (.packet 2 6 9 11 1 true) (by decide)
theorem s8181 (h : Rules v units) : v a239 = false → v a248 = true → v a478 = false → False := h (.packet 2 7 8 10 2 false) (by decide)
theorem s8205 (h : Rules v units) : v a239 = false → v a251 = true → v a481 = false → False := h (.packet 2 7 8 13 2 false) (by decide)
theorem s8232 (h : Rules v units) : v a241 = true → v a254 = false → v a484 = true → False := h (.packet 2 7 9 10 3 true) (by decide)
theorem s8443 (h : Rules v units) : v a248 = false → v a249 = true → v a511 = false → False := h (.packet 2 8 10 11 1 false) (by decide)
theorem s8563 (h : Rules v units) : v a254 = false → v a255 = true → v a526 = false → False := h (.packet 2 9 10 11 1 false) (by decide)
theorem s8844 (h : Rules v units) : v a275 = true → v a276 = false → v a341 = true → False := h (.packet 3 4 5 6 1 true) (by decide)
theorem s8846 (h : Rules v units) : v a275 = true → v a286 = false → v a341 = true → False := h (.packet 3 4 5 6 2 true) (by decide)
theorem s8848 (h : Rules v units) : v a276 = true → v a286 = false → v a341 = true → False := h (.packet 3 4 5 6 3 true) (by decide)
theorem s8851 (h : Rules v units) : v a275 = false → v a277 = true → v a342 = false → False := h (.packet 3 4 5 7 1 false) (by decide)
theorem s8852 (h : Rules v units) : v a275 = true → v a277 = false → v a342 = true → False := h (.packet 3 4 5 7 1 true) (by decide)
theorem s8854 (h : Rules v units) : v a275 = true → v a287 = false → v a342 = true → False := h (.packet 3 4 5 7 2 true) (by decide)
theorem s8855 (h : Rules v units) : v a277 = false → v a287 = true → v a342 = false → False := h (.packet 3 4 5 7 3 false) (by decide)
theorem s8856 (h : Rules v units) : v a277 = true → v a287 = false → v a342 = true → False := h (.packet 3 4 5 7 3 true) (by decide)
theorem s8878 (h : Rules v units) : v a275 = true → v a290 = false → v a345 = true → False := h (.packet 3 4 5 10 2 true) (by decide)
theorem s8886 (h : Rules v units) : v a275 = true → v a291 = false → v a346 = true → False := h (.packet 3 4 5 11 2 true) (by decide)
theorem s8921 (h : Rules v units) : v a276 = false → v a277 = true → v a296 = false → False := h (.packet 3 4 6 7 0 false) (by decide)
theorem s8935 (h : Rules v units) : v a278 = false → v a297 = true → v a352 = false → False := h (.packet 3 4 6 8 3 false) (by decide)
theorem s8950 (h : Rules v units) : v a276 = true → v a299 = false → v a354 = true → False := h (.packet 3 4 6 10 2 true) (by decide)
theorem s8966 (h : Rules v units) : v a276 = true → v a301 = false → v a356 = true → False := h (.packet 3 4 6 12 2 true) (by decide)
theorem s8995 (h : Rules v units) : v a277 = false → v a278 = true → v a360 = false → False := h (.packet 3 4 7 8 1 false) (by decide)
theorem s9010 (h : Rules v units) : v a277 = true → v a280 = false → v a307 = true → False := h (.packet 3 4 7 10 0 true) (by decide)
theorem s9014 (h : Rules v units) : v a277 = true → v a307 = false → v a362 = true → False := h (.packet 3 4 7 10 2 true) (by decide)
theorem s9035 (h : Rules v units) : v a277 = false → v a283 = true → v a365 = false → False := h (.packet 3 4 7 13 1 false) (by decide)
theorem s9114 (h : Rules v units) : v a279 = true → v a280 = false → v a320 = true → False := h (.packet 3 4 9 10 0 true) (by decide)
theorem s9116 (h : Rules v units) : v a279 = true → v a280 = false → v a375 = true → False := h (.packet 3 4 9 10 1 true) (by decide)
theorem s9118 (h : Rules v units) : v a279 = true → v a320 = false → v a375 = true → False := h (.packet 3 4 9 10 2 true) (by decide)
theorem s9126 (h : Rules v units) : v a279 = true → v a321 = false → v a376 = true → False := h (.packet 3 4 9 11 2 true) (by decide)
theorem s9310 (h : Rules v units) : v a286 = true → v a299 = false → v a399 = true → False := h (.packet 3 5 6 10 2 true) (by decide)
theorem s9318 (h : Rules v units) : v a286 = true → v a300 = false → v a400 = true → False := h (.packet 3 5 6 11 2 true) (by decide)
theorem s9326 (h : Rules v units) : v a286 = true → v a301 = false → v a401 = true → False := h (.packet 3 5 6 12 2 true) (by decide)
theorem s9367 (h : Rules v units) : v a289 = false → v a306 = true → v a406 = false → False := h (.packet 3 5 7 9 3 false) (by decide)
theorem s9372 (h : Rules v units) : v a287 = true → v a290 = false → v a407 = true → False := h (.packet 3 5 7 10 1 true) (by decide)
theorem s9374 (h : Rules v units) : v a287 = true → v a307 = false → v a407 = true → False := h (.packet 3 5 7 10 2 true) (by decide)
theorem s9476 (h : Rules v units) : v a289 = true → v a290 = false → v a420 = true → False := h (.packet 3 5 9 10 1 true) (by decide)
theorem s9478 (h : Rules v units) : v a289 = true → v a320 = false → v a420 = true → False := h (.packet 3 5 9 10 2 true) (by decide)
theorem s9764 (h : Rules v units) : v a298 = true → v a299 = false → v a456 = true → False := h (.packet 3 6 9 10 1 true) (by decide)
theorem s9772 (h : Rules v units) : v a298 = true → v a300 = false → v a457 = true → False := h (.packet 3 6 9 11 1 true) (by decide)
theorem s9822 (h : Rules v units) : v a299 = true → v a327 = false → v a463 = true → False := h (.packet 3 6 10 12 2 true) (by decide)
theorem s9852 (h : Rules v units) : v a300 = true → v a301 = false → v a467 = true → False := h (.packet 3 6 11 12 1 true) (by decide)
theorem s9941 (h : Rules v units) : v a305 = false → v a314 = true → v a478 = false → False := h (.packet 3 7 8 10 2 false) (by decide)
theorem s9992 (h : Rules v units) : v a307 = true → v a320 = false → v a484 = true → False := h (.packet 3 7 9 10 3 true) (by decide)
theorem s9998 (h : Rules v units) : v a306 = true → v a321 = false → v a485 = true → False := h (.packet 3 7 9 11 2 true) (by decide)
theorem s10323 (h : Rules v units) : v a320 = false → v a321 = true → v a526 = false → False := h (.packet 3 9 10 11 1 false) (by decide)
theorem s10444 (h : Rules v units) : v a326 = true → v a327 = false → v a541 = true → False := h (.packet 3 10 11 12 1 true) (by decide)
theorem s10601 (h : Rules v units) : v a341 = false → v a342 = true → v a351 = false → False := h (.packet 4 5 6 7 0 false) (by decide)
theorem s10623 (h : Rules v units) : v a344 = false → v a353 = true → v a398 = false → False := h (.packet 4 5 6 9 3 false) (by decide)
theorem s10638 (h : Rules v units) : v a341 = true → v a355 = false → v a400 = true → False := h (.packet 4 5 6 11 2 true) (by decide)
theorem s10646 (h : Rules v units) : v a341 = true → v a356 = false → v a401 = true → False := h (.packet 4 5 6 12 2 true) (by decide)
theorem s10677 (h : Rules v units) : v a342 = false → v a360 = true → v a405 = false → False := h (.packet 4 5 7 8 2 false) (by decide)
theorem s10679 (h : Rules v units) : v a343 = false → v a360 = true → v a405 = false → False := h (.packet 4 5 7 8 3 false) (by decide)
theorem s10681 (h : Rules v units) : v a342 = false → v a344 = true → v a361 = false → False := h (.packet 4 5 7 9 0 false) (by decide)
theorem s10685 (h : Rules v units) : v a342 = false → v a361 = true → v a406 = false → False := h (.packet 4 5 7 9 2 false) (by decide)
theorem s10687 (h : Rules v units) : v a344 = false → v a361 = true → v a406 = false → False := h (.packet 4 5 7 9 3 false) (by decide)
theorem s10717 (h : Rules v units) : v a342 = false → v a365 = true → v a410 = false → False := h (.packet 4 5 7 13 2 false) (by decide)
theorem s10745 (h : Rules v units) : v a343 = false → v a345 = true → v a369 = false → False := h (.packet 4 5 8 10 0 false) (by decide)
theorem s10773 (h : Rules v units) : v a343 = false → v a372 = true → v a417 = false → False := h (.packet 4 5 8 13 2 false) (by decide)
theorem s10794 (h : Rules v units) : v a344 = true → v a345 = false → v a375 = true → False := h (.packet 4 5 9 10 0 true) (by decide)
theorem s10976 (h : Rules v units) : v a353 = true → v a361 = false → v a442 = true → False := h (.packet 4 6 7 9 3 true) (by decide)
theorem s11084 (h : Rules v units) : v a353 = true → v a354 = false → v a456 = true → False := h (.packet 4 6 9 10 1 true) (by decide)
theorem s11092 (h : Rules v units) : v a353 = true → v a355 = false → v a457 = true → False := h (.packet 4 6 9 11 1 true) (by decide)
theorem s11174 (h : Rules v units) : v a355 = true → v a386 = false → v a467 = true → False := h (.packet 4 6 11 12 2 true) (by decide)
theorem s11250 (h : Rules v units) : v a360 = true → v a361 = false → v a368 = true → False := h (.packet 4 7 8 9 0 true) (by decide)
theorem s11261 (h : Rules v units) : v a360 = false → v a369 = true → v a478 = false → False := h (.packet 4 7 8 10 2 false) (by decide)
theorem s11277 (h : Rules v units) : v a360 = false → v a371 = true → v a480 = false → False := h (.packet 4 7 8 12 2 false) (by decide)
theorem s11285 (h : Rules v units) : v a360 = false → v a372 = true → v a481 = false → False := h (.packet 4 7 8 13 2 false) (by decide)
theorem s11286 (h : Rules v units) : v a360 = true → v a372 = false → v a481 = true → False := h (.packet 4 7 8 13 2 true) (by decide)
theorem s11293 (h : Rules v units) : v a360 = false → v a373 = true → v a482 = false → False := h (.packet 4 7 8 14 2 false) (by decide)
theorem s11307 (h : Rules v units) : v a361 = false → v a362 = true → v a484 = false → False := h (.packet 4 7 9 10 1 false) (by decide)
theorem s11309 (h : Rules v units) : v a361 = false → v a375 = true → v a484 = false → False := h (.packet 4 7 9 10 2 false) (by decide)
theorem s11310 (h : Rules v units) : v a361 = true → v a375 = false → v a484 = true → False := h (.packet 4 7 9 10 2 true) (by decide)
theorem s11318 (h : Rules v units) : v a361 = true → v a376 = false → v a485 = true → False := h (.packet 4 7 9 11 2 true) (by decide)
theorem s11331 (h : Rules v units) : v a361 = false → v a365 = true → v a487 = false → False := h (.packet 4 7 9 13 1 false) (by decide)
theorem s11355 (h : Rules v units) : v a362 = false → v a363 = true → v a490 = false → False := h (.packet 4 7 10 11 1 false) (by decide)
theorem s11523 (h : Rules v units) : v a369 = false → v a370 = true → v a511 = false → False := h (.packet 4 8 10 11 1 false) (by decide)
theorem s11539 (h : Rules v units) : v a369 = false → v a372 = true → v a513 = false → False := h (.packet 4 8 10 13 1 false) (by decide)
theorem s11543 (h : Rules v units) : v a372 = false → v a383 = true → v a513 = false → False := h (.packet 4 8 10 13 3 false) (by decide)
theorem s11563 (h : Rules v units) : v a370 = false → v a371 = true → v a516 = false → False := h (.packet 4 8 11 12 1 false) (by decide)
theorem s11571 (h : Rules v units) : v a370 = false → v a372 = true → v a517 = false → False := h (.packet 4 8 11 13 1 false) (by decide)
theorem s11619 (h : Rules v units) : v a372 = false → v a373 = true → v a523 = false → False := h (.packet 4 8 13 14 1 false) (by decide)
theorem s11621 (h : Rules v units) : v a372 = false → v a393 = true → v a523 = false → False := h (.packet 4 8 13 14 2 false) (by decide)
theorem s11629 (h : Rules v units) : v a372 = false → v a394 = true → v a524 = false → False := h (.packet 4 8 13 15 2 false) (by decide)
theorem s11637 (h : Rules v units) : v a373 = false → v a395 = true → v a525 = false → False := h (.packet 4 8 14 15 2 false) (by decide)
theorem s11643 (h : Rules v units) : v a375 = false → v a376 = true → v a526 = false → False := h (.packet 4 9 10 11 1 false) (by decide)
theorem s11741 (h : Rules v units) : v a378 = false → v a393 = true → v a538 = false → False := h (.packet 4 9 13 14 2 false) (by decide)
theorem s11936 (h : Rules v units) : v a398 = true → v a406 = false → v a442 = true → False := h (.packet 5 6 7 9 3 true) (by decide)
theorem s12015 (h : Rules v units) : v a401 = false → v a416 = true → v a452 = false → False := h (.packet 5 6 8 12 3 false) (by decide)
theorem s12044 (h : Rules v units) : v a398 = true → v a399 = false → v a456 = true → False := h (.packet 5 6 9 10 1 true) (by decide)
theorem s12045 (h : Rules v units) : v a398 = false → v a420 = true → v a456 = false → False := h (.packet 5 6 9 10 2 false) (by decide)
theorem s12052 (h : Rules v units) : v a398 = true → v a400 = false → v a457 = true → False := h (.packet 5 6 9 11 1 true) (by decide)
theorem s12102 (h : Rules v units) : v a399 = true → v a427 = false → v a463 = true → False := h (.packet 5 6 10 12 2 true) (by decide)
theorem s12132 (h : Rules v units) : v a400 = true → v a401 = false → v a467 = true → False := h (.packet 5 6 11 12 1 true) (by decide)
theorem s12134 (h : Rules v units) : v a400 = true → v a431 = false → v a467 = true → False := h (.packet 5 6 11 12 2 true) (by decide)
theorem s12210 (h : Rules v units) : v a405 = true → v a406 = false → v a413 = true → False := h (.packet 5 7 8 9 0 true) (by decide)
theorem s12221 (h : Rules v units) : v a405 = false → v a414 = true → v a478 = false → False := h (.packet 5 7 8 10 2 false) (by decide)
theorem s12245 (h : Rules v units) : v a405 = false → v a417 = true → v a481 = false → False := h (.packet 5 7 8 13 2 false) (by decide)
theorem s12253 (h : Rules v units) : v a405 = false → v a418 = true → v a482 = false → False := h (.packet 5 7 8 14 2 false) (by decide)
theorem s12269 (h : Rules v units) : v a406 = false → v a420 = true → v a484 = false → False := h (.packet 5 7 9 10 2 false) (by decide)
theorem s12276 (h : Rules v units) : v a406 = true → v a408 = false → v a485 = true → False := h (.packet 5 7 9 11 1 true) (by decide)
theorem s12278 (h : Rules v units) : v a406 = true → v a421 = false → v a485 = true → False := h (.packet 5 7 9 11 2 true) (by decide)
theorem s12280 (h : Rules v units) : v a408 = true → v a421 = false → v a485 = true → False := h (.packet 5 7 9 11 3 true) (by decide)
theorem s12320 (h : Rules v units) : v a408 = true → v a426 = false → v a490 = true → False := h (.packet 5 7 10 11 3 true) (by decide)
theorem s12357 (h : Rules v units) : v a408 = false → v a431 = true → v a495 = false → False := h (.packet 5 7 11 12 2 false) (by decide)
theorem s12365 (h : Rules v units) : v a408 = false → v a432 = true → v a496 = false → False := h (.packet 5 7 11 13 2 false) (by decide)
theorem s12397 (h : Rules v units) : v a409 = false → v a436 = true → v a500 = false → False := h (.packet 5 7 12 14 2 false) (by decide)
theorem s12413 (h : Rules v units) : v a410 = false → v a438 = true → v a502 = false → False := h (.packet 5 7 13 14 2 false) (by decide)
theorem s12447 (h : Rules v units) : v a415 = false → v a421 = true → v a506 = false → False := h (.packet 5 8 9 11 3 false) (by decide)
theorem s12483 (h : Rules v units) : v a414 = false → v a415 = true → v a511 = false → False := h (.packet 5 8 10 11 1 false) (by decide)
theorem s12499 (h : Rules v units) : v a414 = false → v a417 = true → v a513 = false → False := h (.packet 5 8 10 13 1 false) (by decide)
theorem s12503 (h : Rules v units) : v a417 = false → v a428 = true → v a513 = false → False := h (.packet 5 8 10 13 3 false) (by decide)
theorem s12581 (h : Rules v units) : v a417 = false → v a438 = true → v a523 = false → False := h (.packet 5 8 13 14 2 false) (by decide)
theorem s12589 (h : Rules v units) : v a417 = false → v a439 = true → v a524 = false → False := h (.packet 5 8 13 15 2 false) (by decide)
theorem s12597 (h : Rules v units) : v a418 = false → v a440 = true → v a525 = false → False := h (.packet 5 8 14 15 2 false) (by decide)
theorem s12603 (h : Rules v units) : v a420 = false → v a421 = true → v a526 = false → False := h (.packet 5 9 10 11 1 false) (by decide)
theorem s12724 (h : Rules v units) : v a426 = true → v a427 = false → v a541 = true → False := h (.packet 5 10 11 12 1 true) (by decide)
theorem s12732 (h : Rules v units) : v a426 = true → v a428 = false → v a542 = true → False := h (.packet 5 10 11 13 1 true) (by decide)
theorem s12807 (h : Rules v units) : v a432 = false → v a435 = true → v a551 = false → False := h (.packet 5 11 12 13 3 false) (by decide)
theorem s12884 (h : Rules v units) : v a441 = true → v a442 = false → v a477 = true → False := h (.packet 6 7 8 9 1 true) (by decide)
theorem s12890 (h : Rules v units) : v a441 = true → v a443 = false → v a450 = true → False := h (.packet 6 7 8 10 0 true) (by decide)
theorem s12892 (h : Rules v units) : v a441 = true → v a443 = false → v a478 = true → False := h (.packet 6 7 8 10 1 true) (by decide)
theorem s12906 (h : Rules v units) : v a441 = true → v a445 = false → v a452 = true → False := h (.packet 6 7 8 12 0 true) (by decide)
theorem s12916 (h : Rules v units) : v a441 = true → v a446 = false → v a481 = true → False := h (.packet 6 7 8 13 1 true) (by decide)
theorem s12948 (h : Rules v units) : v a442 = true → v a444 = false → v a485 = true → False := h (.packet 6 7 9 11 1 true) (by decide)
theorem s12950 (h : Rules v units) : v a442 = true → v a457 = false → v a485 = true → False := h (.packet 6 7 9 11 2 true) (by decide)
theorem s12992 (h : Rules v units) : v a444 = true → v a462 = false → v a490 = true → False := h (.packet 6 7 10 11 3 true) (by decide)
theorem s13292 (h : Rules v units) : v a456 = true → v a459 = false → v a528 = true → False := h (.packet 6 9 10 13 1 true) (by decide)
theorem s13394 (h : Rules v units) : v a462 = true → v a463 = false → v a467 = true → False := h (.packet 6 10 11 12 0 true) (by decide)
theorem s13396 (h : Rules v units) : v a462 = true → v a463 = false → v a541 = true → False := h (.packet 6 10 11 12 1 true) (by decide)
theorem s13402 (h : Rules v units) : v a462 = true → v a464 = false → v a468 = true → False := h (.packet 6 10 11 13 0 true) (by decide)
theorem s13404 (h : Rules v units) : v a462 = true → v a464 = false → v a542 = true → False := h (.packet 6 10 11 13 1 true) (by decide)
theorem s13567 (h : Rules v units) : v a479 = false → v a485 = true → v a506 = false → False := h (.packet 7 8 9 11 3 false) (by decide)
theorem s13603 (h : Rules v units) : v a478 = false → v a479 = true → v a511 = false → False := h (.packet 7 8 10 11 1 false) (by decide)
theorem s13619 (h : Rules v units) : v a478 = false → v a481 = true → v a513 = false → False := h (.packet 7 8 10 13 1 false) (by decide)
theorem s13623 (h : Rules v units) : v a481 = false → v a492 = true → v a513 = false → False := h (.packet 7 8 10 13 3 false) (by decide)
theorem s13699 (h : Rules v units) : v a481 = false → v a482 = true → v a523 = false → False := h (.packet 7 8 13 14 1 false) (by decide)
theorem s13701 (h : Rules v units) : v a481 = false → v a502 = true → v a523 = false → False := h (.packet 7 8 13 14 2 false) (by decide)
theorem s13709 (h : Rules v units) : v a481 = false → v a503 = true → v a524 = false → False := h (.packet 7 8 13 15 2 false) (by decide)
theorem s13717 (h : Rules v units) : v a482 = false → v a504 = true → v a525 = false → False := h (.packet 7 8 14 15 2 false) (by decide)
theorem s13723 (h : Rules v units) : v a484 = false → v a485 = true → v a526 = false → False := h (.packet 7 9 10 11 1 false) (by decide)
theorem s13728 (h : Rules v units) : v a485 = true → v a490 = false → v a526 = true → False := h (.packet 7 9 10 11 3 true) (by decide)
theorem s13737 (h : Rules v units) : v a484 = false → v a487 = true → v a492 = false → False := h (.packet 7 9 10 13 0 false) (by decide)
theorem s14181 (h : Rules v units) : v a513 = false → v a523 = true → v a548 = false → False := h (.packet 8 10 13 14 2 false) (by decide)
theorem s14205 (h : Rules v units) : v a516 = false → v a520 = true → v a551 = false → False := h (.packet 8 11 12 13 2 false) (by decide)
theorem s14286 (h : Rules v units) : v a526 = true → v a531 = false → v a541 = true → False := h (.packet 9 10 11 12 2 true) (by decide)
theorem s14288 (h : Rules v units) : v a527 = true → v a531 = false → v a541 = true → False := h (.packet 9 10 11 12 3 true) (by decide)
theorem s14365 (h : Rules v units) : v a531 = false → v a535 = true → v a551 = false → False := h (.packet 9 11 12 13 2 false) (by decide)
theorem s14389 (h : Rules v units) : v a532 = false → v a538 = true → v a554 = false → False := h (.packet 9 11 13 14 2 false) (by decide)
theorem s14445 (h : Rules v units) : v a541 = false → v a545 = true → v a551 = false → False := h (.packet 10 11 12 13 2 false) (by decide)
theorem s14447 (h : Rules v units) : v a542 = false → v a545 = true → v a551 = false → False := h (.packet 10 11 12 13 3 false) (by decide)
theorem s14558 (h : Rules v units) : v a557 = true → v a559 = false → v a560 = true → False := h (.packet 12 13 14 15 2 true) (by decide)
theorem s14562 (h : Rules v units) : v a1 = true → v a106 = true → v a198 = true → False := h (.noTrue5 0 1 2 3 5) (by decide)
theorem s14563 (h : Rules v units) : v a1 = true → v a106 = true → v a199 = true → False := h (.noTrue5 0 1 2 3 6) (by decide)
theorem s14564 (h : Rules v units) : v a1 = true → v a106 = true → v a200 = true → False := h (.noTrue5 0 1 2 3 7) (by decide)
theorem s14567 (h : Rules v units) : v a1 = true → v a106 = true → v a203 = true → False := h (.noTrue5 0 1 2 3 10) (by decide)
theorem s14568 (h : Rules v units) : v a1 = true → v a106 = true → v a204 = true → False := h (.noTrue5 0 1 2 3 11) (by decide)
theorem s14569 (h : Rules v units) : v a1 = true → v a106 = true → v a205 = true → False := h (.noTrue5 0 1 2 3 12) (by decide)
theorem s14573 (h : Rules v units) : v a1 = true → v a107 = true → v a209 = true → False := h (.noTrue5 0 1 2 4 5) (by decide)
theorem s14574 (h : Rules v units) : v a1 = true → v a107 = true → v a210 = true → False := h (.noTrue5 0 1 2 4 6) (by decide)
theorem s14575 (h : Rules v units) : v a1 = true → v a107 = true → v a211 = true → False := h (.noTrue5 0 1 2 4 7) (by decide)
theorem s14578 (h : Rules v units) : v a1 = true → v a107 = true → v a214 = true → False := h (.noTrue5 0 1 2 4 10) (by decide)
theorem s14584 (h : Rules v units) : v a1 = true → v a108 = true → v a220 = true → False := h (.noTrue5 0 1 2 5 6) (by decide)
theorem s14585 (h : Rules v units) : v a1 = true → v a108 = true → v a221 = true → False := h (.noTrue5 0 1 2 5 7) (by decide)
theorem s14588 (h : Rules v units) : v a1 = true → v a108 = true → v a224 = true → False := h (.noTrue5 0 1 2 5 10) (by decide)
theorem s14589 (h : Rules v units) : v a1 = true → v a108 = true → v a225 = true → False := h (.noTrue5 0 1 2 5 11) (by decide)
theorem s14590 (h : Rules v units) : v a1 = true → v a108 = true → v a226 = true → False := h (.noTrue5 0 1 2 5 12) (by decide)
theorem s14597 (h : Rules v units) : v a1 = true → v a109 = true → v a233 = true → False := h (.noTrue5 0 1 2 6 10) (by decide)
theorem s14598 (h : Rules v units) : v a1 = true → v a109 = true → v a234 = true → False := h (.noTrue5 0 1 2 6 11) (by decide)
theorem s14599 (h : Rules v units) : v a1 = true → v a109 = true → v a235 = true → False := h (.noTrue5 0 1 2 6 12) (by decide)
theorem s14605 (h : Rules v units) : v a1 = true → v a110 = true → v a241 = true → False := h (.noTrue5 0 1 2 7 10) (by decide)
theorem s14611 (h : Rules v units) : v a1 = true → v a111 = true → v a247 = true → False := h (.noTrue5 0 1 2 8 9) (by decide)
theorem s14639 (h : Rules v units) : v a2 = true → v a119 = true → v a275 = true → False := h (.noTrue5 0 1 3 4 5) (by decide)
theorem s14640 (h : Rules v units) : v a2 = true → v a119 = true → v a276 = true → False := h (.noTrue5 0 1 3 4 6) (by decide)
theorem s14644 (h : Rules v units) : v a2 = true → v a119 = true → v a280 = true → False := h (.noTrue5 0 1 3 4 10) (by decide)
theorem s14645 (h : Rules v units) : v a2 = true → v a119 = true → v a281 = true → False := h (.noTrue5 0 1 3 4 11) (by decide)
theorem s14646 (h : Rules v units) : v a2 = true → v a119 = true → v a282 = true → False := h (.noTrue5 0 1 3 4 12) (by decide)
theorem s14650 (h : Rules v units) : v a2 = true → v a120 = true → v a286 = true → False := h (.noTrue5 0 1 3 5 6) (by decide)
theorem s14651 (h : Rules v units) : v a2 = true → v a120 = true → v a287 = true → False := h (.noTrue5 0 1 3 5 7) (by decide)
theorem s14654 (h : Rules v units) : v a2 = true → v a120 = true → v a290 = true → False := h (.noTrue5 0 1 3 5 10) (by decide)
theorem s14655 (h : Rules v units) : v a2 = true → v a120 = true → v a291 = true → False := h (.noTrue5 0 1 3 5 11) (by decide)
theorem s14656 (h : Rules v units) : v a2 = true → v a120 = true → v a292 = true → False := h (.noTrue5 0 1 3 5 12) (by decide)
theorem s14663 (h : Rules v units) : v a2 = true → v a121 = true → v a299 = true → False := h (.noTrue5 0 1 3 6 10) (by decide)
theorem s14664 (h : Rules v units) : v a2 = true → v a121 = true → v a300 = true → False := h (.noTrue5 0 1 3 6 11) (by decide)
theorem s14665 (h : Rules v units) : v a2 = true → v a121 = true → v a301 = true → False := h (.noTrue5 0 1 3 6 12) (by decide)
theorem s14671 (h : Rules v units) : v a2 = true → v a122 = true → v a307 = true → False := h (.noTrue5 0 1 3 7 10) (by decide)
theorem s14672 (h : Rules v units) : v a2 = true → v a122 = true → v a308 = true → False := h (.noTrue5 0 1 3 7 11) (by decide)
theorem s14677 (h : Rules v units) : v a2 = true → v a123 = true → v a313 = true → False := h (.noTrue5 0 1 3 8 9) (by decide)
theorem s14685 (h : Rules v units) : v a2 = true → v a124 = true → v a321 = true → False := h (.noTrue5 0 1 3 9 11) (by decide)
theorem s14705 (h : Rules v units) : v a3 = true → v a131 = true → v a341 = true → False := h (.noTrue5 0 1 4 5 6) (by decide)
theorem s14706 (h : Rules v units) : v a3 = true → v a131 = true → v a342 = true → False := h (.noTrue5 0 1 4 5 7) (by decide)
theorem s14732 (h : Rules v units) : v a3 = true → v a134 = true → v a368 = true → False := h (.noTrue5 0 1 4 8 9) (by decide)
theorem s14763 (h : Rules v units) : v a4 = true → v a142 = true → v a399 = true → False := h (.noTrue5 0 1 5 6 10) (by decide)
theorem s14764 (h : Rules v units) : v a4 = true → v a142 = true → v a400 = true → False := h (.noTrue5 0 1 5 6 11) (by decide)
theorem s14765 (h : Rules v units) : v a4 = true → v a142 = true → v a401 = true → False := h (.noTrue5 0 1 5 6 12) (by decide)
theorem s14777 (h : Rules v units) : v a4 = true → v a144 = true → v a413 = true → False := h (.noTrue5 0 1 5 8 9) (by decide)
theorem s14936 (h : Rules v units) : v a15 = true → v a198 = true → v a286 = true → False := h (.noTrue5 0 2 3 5 6) (by decide)
theorem s14940 (h : Rules v units) : v a15 = true → v a198 = true → v a290 = true → False := h (.noTrue5 0 2 3 5 10) (by decide)
theorem s14941 (h : Rules v units) : v a15 = true → v a198 = true → v a291 = true → False := h (.noTrue5 0 2 3 5 11) (by decide)
theorem s14942 (h : Rules v units) : v a15 = true → v a198 = true → v a292 = true → False := h (.noTrue5 0 2 3 5 12) (by decide)
theorem s14949 (h : Rules v units) : v a15 = true → v a199 = true → v a299 = true → False := h (.noTrue5 0 2 3 6 10) (by decide)
theorem s14950 (h : Rules v units) : v a15 = true → v a199 = true → v a300 = true → False := h (.noTrue5 0 2 3 6 11) (by decide)
theorem s14951 (h : Rules v units) : v a15 = true → v a199 = true → v a301 = true → False := h (.noTrue5 0 2 3 6 12) (by decide)
theorem s14957 (h : Rules v units) : v a15 = true → v a200 = true → v a307 = true → False := h (.noTrue5 0 2 3 7 10) (by decide)
theorem s14963 (h : Rules v units) : v a15 = true → v a201 = true → v a313 = true → False := h (.noTrue5 0 2 3 8 9) (by decide)
theorem s14970 (h : Rules v units) : v a15 = true → v a202 = true → v a320 = true → False := h (.noTrue5 0 2 3 9 10) (by decide)
theorem s14971 (h : Rules v units) : v a15 = true → v a202 = true → v a321 = true → False := h (.noTrue5 0 2 3 9 11) (by decide)
theorem s14991 (h : Rules v units) : v a16 = true → v a209 = true → v a341 = true → False := h (.noTrue5 0 2 4 5 6) (by decide)
theorem s15004 (h : Rules v units) : v a16 = true → v a210 = true → v a354 = true → False := h (.noTrue5 0 2 4 6 10) (by decide)
theorem s15018 (h : Rules v units) : v a16 = true → v a212 = true → v a368 = true → False := h (.noTrue5 0 2 4 8 9) (by decide)
theorem s15058 (h : Rules v units) : v a17 = true → v a221 = true → v a408 = true → False := h (.noTrue5 0 2 5 7 11) (by decide)
theorem s15071 (h : Rules v units) : v a17 = true → v a223 = true → v a421 = true → False := h (.noTrue5 0 2 5 9 11) (by decide)
theorem s15135 (h : Rules v units) : v a19 = true → v a240 = true → v a485 = true → False := h (.noTrue5 0 2 7 9 11) (by decide)
theorem s15211 (h : Rules v units) : v a28 = true → v a275 = true → v a341 = true → False := h (.noTrue5 0 3 4 5 6) (by decide)
theorem s15215 (h : Rules v units) : v a28 = true → v a275 = true → v a345 = true → False := h (.noTrue5 0 3 4 5 10) (by decide)
theorem s15216 (h : Rules v units) : v a28 = true → v a275 = true → v a346 = true → False := h (.noTrue5 0 3 4 5 11) (by decide)
theorem s15217 (h : Rules v units) : v a28 = true → v a275 = true → v a347 = true → False := h (.noTrue5 0 3 4 5 12) (by decide)
theorem s15224 (h : Rules v units) : v a28 = true → v a276 = true → v a354 = true → False := h (.noTrue5 0 3 4 6 10) (by decide)
theorem s15225 (h : Rules v units) : v a28 = true → v a276 = true → v a355 = true → False := h (.noTrue5 0 3 4 6 11) (by decide)
theorem s15226 (h : Rules v units) : v a28 = true → v a276 = true → v a356 = true → False := h (.noTrue5 0 3 4 6 12) (by decide)
theorem s15232 (h : Rules v units) : v a28 = true → v a277 = true → v a362 = true → False := h (.noTrue5 0 3 4 7 10) (by decide)
theorem s15246 (h : Rules v units) : v a28 = true → v a279 = true → v a376 = true → False := h (.noTrue5 0 3 4 9 11) (by decide)
theorem s15269 (h : Rules v units) : v a29 = true → v a286 = true → v a399 = true → False := h (.noTrue5 0 3 5 6 10) (by decide)
theorem s15270 (h : Rules v units) : v a29 = true → v a286 = true → v a400 = true → False := h (.noTrue5 0 3 5 6 11) (by decide)
theorem s15271 (h : Rules v units) : v a29 = true → v a286 = true → v a401 = true → False := h (.noTrue5 0 3 5 6 12) (by decide)
theorem s15291 (h : Rules v units) : v a29 = true → v a289 = true → v a421 = true → False := h (.noTrue5 0 3 5 9 11) (by decide)
theorem s15301 (h : Rules v units) : v a29 = true → v a291 = true → v a431 = true → False := h (.noTrue5 0 3 5 11 12) (by decide)
theorem s15327 (h : Rules v units) : v a30 = true → v a298 = true → v a457 = true → False := h (.noTrue5 0 3 6 9 11) (by decide)
theorem s15333 (h : Rules v units) : v a30 = true → v a299 = true → v a463 = true → False := h (.noTrue5 0 3 6 10 12) (by decide)
theorem s15337 (h : Rules v units) : v a30 = true → v a300 = true → v a467 = true → False := h (.noTrue5 0 3 6 11 12) (by decide)
theorem s15456 (h : Rules v units) : v a40 = true → v a344 = true → v a421 = true → False := h (.noTrue5 0 4 5 9 11) (by decide)
theorem s15492 (h : Rules v units) : v a41 = true → v a353 = true → v a457 = true → False := h (.noTrue5 0 4 6 9 11) (by decide)
theorem s15498 (h : Rules v units) : v a41 = true → v a354 = true → v a463 = true → False := h (.noTrue5 0 4 6 10 12) (by decide)
theorem s15520 (h : Rules v units) : v a42 = true → v a361 = true → v a485 = true → False := h (.noTrue5 0 4 7 9 11) (by decide)
theorem s15612 (h : Rules v units) : v a51 = true → v a398 = true → v a457 = true → False := h (.noTrue5 0 5 6 9 11) (by decide)
theorem s15622 (h : Rules v units) : v a51 = true → v a400 = true → v a467 = true → False := h (.noTrue5 0 5 6 11 12) (by decide)
theorem s15640 (h : Rules v units) : v a52 = true → v a406 = true → v a485 = true → False := h (.noTrue5 0 5 7 9 11) (by decide)
theorem s15937 (h : Rules v units) : v a106 = true → v a198 = true → v a286 = true → False := h (.noTrue5 1 2 3 5 6) (by decide)
theorem s15941 (h : Rules v units) : v a106 = true → v a198 = true → v a290 = true → False := h (.noTrue5 1 2 3 5 10) (by decide)
theorem s15942 (h : Rules v units) : v a106 = true → v a198 = true → v a291 = true → False := h (.noTrue5 1 2 3 5 11) (by decide)
theorem s15943 (h : Rules v units) : v a106 = true → v a198 = true → v a292 = true → False := h (.noTrue5 1 2 3 5 12) (by decide)
theorem s15950 (h : Rules v units) : v a106 = true → v a199 = true → v a299 = true → False := h (.noTrue5 1 2 3 6 10) (by decide)
theorem s15951 (h : Rules v units) : v a106 = true → v a199 = true → v a300 = true → False := h (.noTrue5 1 2 3 6 11) (by decide)
theorem s15952 (h : Rules v units) : v a106 = true → v a199 = true → v a301 = true → False := h (.noTrue5 1 2 3 6 12) (by decide)
theorem s15958 (h : Rules v units) : v a106 = true → v a200 = true → v a307 = true → False := h (.noTrue5 1 2 3 7 10) (by decide)
theorem s15964 (h : Rules v units) : v a106 = true → v a201 = true → v a313 = true → False := h (.noTrue5 1 2 3 8 9) (by decide)
theorem s15972 (h : Rules v units) : v a106 = true → v a202 = true → v a321 = true → False := h (.noTrue5 1 2 3 9 11) (by decide)
theorem s15978 (h : Rules v units) : v a106 = true → v a203 = true → v a327 = true → False := h (.noTrue5 1 2 3 10 12) (by decide)
theorem s15992 (h : Rules v units) : v a107 = true → v a209 = true → v a341 = true → False := h (.noTrue5 1 2 4 5 6) (by decide)
theorem s15993 (h : Rules v units) : v a107 = true → v a209 = true → v a342 = true → False := h (.noTrue5 1 2 4 5 7) (by decide)
theorem s15996 (h : Rules v units) : v a107 = true → v a209 = true → v a345 = true → False := h (.noTrue5 1 2 4 5 10) (by decide)
theorem s15998 (h : Rules v units) : v a107 = true → v a209 = true → v a347 = true → False := h (.noTrue5 1 2 4 5 12) (by decide)
theorem s16005 (h : Rules v units) : v a107 = true → v a210 = true → v a354 = true → False := h (.noTrue5 1 2 4 6 10) (by decide)
theorem s16006 (h : Rules v units) : v a107 = true → v a210 = true → v a355 = true → False := h (.noTrue5 1 2 4 6 11) (by decide)
theorem s16007 (h : Rules v units) : v a107 = true → v a210 = true → v a356 = true → False := h (.noTrue5 1 2 4 6 12) (by decide)
theorem s16013 (h : Rules v units) : v a107 = true → v a211 = true → v a362 = true → False := h (.noTrue5 1 2 4 7 10) (by decide)
theorem s16014 (h : Rules v units) : v a107 = true → v a211 = true → v a363 = true → False := h (.noTrue5 1 2 4 7 11) (by decide)
theorem s16019 (h : Rules v units) : v a107 = true → v a212 = true → v a368 = true → False := h (.noTrue5 1 2 4 8 9) (by decide)
theorem s16027 (h : Rules v units) : v a107 = true → v a213 = true → v a376 = true → False := h (.noTrue5 1 2 4 9 11) (by decide)
theorem s16033 (h : Rules v units) : v a107 = true → v a214 = true → v a382 = true → False := h (.noTrue5 1 2 4 10 12) (by decide)
theorem s16037 (h : Rules v units) : v a107 = true → v a215 = true → v a386 = true → False := h (.noTrue5 1 2 4 11 12) (by decide)
theorem s16050 (h : Rules v units) : v a108 = true → v a220 = true → v a399 = true → False := h (.noTrue5 1 2 5 6 10) (by decide)
theorem s16051 (h : Rules v units) : v a108 = true → v a220 = true → v a400 = true → False := h (.noTrue5 1 2 5 6 11) (by decide)
theorem s16052 (h : Rules v units) : v a108 = true → v a220 = true → v a401 = true → False := h (.noTrue5 1 2 5 6 12) (by decide)
theorem s16058 (h : Rules v units) : v a108 = true → v a221 = true → v a407 = true → False := h (.noTrue5 1 2 5 7 10) (by decide)
theorem s16064 (h : Rules v units) : v a108 = true → v a222 = true → v a413 = true → False := h (.noTrue5 1 2 5 8 9) (by decide)
theorem s16072 (h : Rules v units) : v a108 = true → v a223 = true → v a421 = true → False := h (.noTrue5 1 2 5 9 11) (by decide)
theorem s16078 (h : Rules v units) : v a108 = true → v a224 = true → v a427 = true → False := h (.noTrue5 1 2 5 10 12) (by decide)
theorem s16082 (h : Rules v units) : v a108 = true → v a225 = true → v a431 = true → False := h (.noTrue5 1 2 5 11 12) (by decide)
theorem s16108 (h : Rules v units) : v a109 = true → v a232 = true → v a457 = true → False := h (.noTrue5 1 2 6 9 11) (by decide)
theorem s16114 (h : Rules v units) : v a109 = true → v a233 = true → v a463 = true → False := h (.noTrue5 1 2 6 10 12) (by decide)
theorem s16118 (h : Rules v units) : v a109 = true → v a234 = true → v a467 = true → False := h (.noTrue5 1 2 6 11 12) (by decide)
theorem s16128 (h : Rules v units) : v a110 = true → v a239 = true → v a477 = true → False := h (.noTrue5 1 2 7 8 9) (by decide)
theorem s16136 (h : Rules v units) : v a110 = true → v a240 = true → v a485 = true → False := h (.noTrue5 1 2 7 9 11) (by decide)
theorem s16141 (h : Rules v units) : v a110 = true → v a241 = true → v a490 = true → False := h (.noTrue5 1 2 7 10 11) (by decide)
theorem s16142 (h : Rules v units) : v a110 = true → v a241 = true → v a491 = true → False := h (.noTrue5 1 2 7 10 12) (by decide)
theorem s16146 (h : Rules v units) : v a110 = true → v a242 = true → v a495 = true → False := h (.noTrue5 1 2 7 11 12) (by decide)
theorem s16192 (h : Rules v units) : v a113 = true → v a260 = true → v a541 = true → False := h (.noTrue5 1 2 10 11 12) (by decide)
theorem s16212 (h : Rules v units) : v a119 = true → v a275 = true → v a341 = true → False := h (.noTrue5 1 3 4 5 6) (by decide)
theorem s16213 (h : Rules v units) : v a119 = true → v a275 = true → v a342 = true → False := h (.noTrue5 1 3 4 5 7) (by decide)
theorem s16216 (h : Rules v units) : v a119 = true → v a275 = true → v a345 = true → False := h (.noTrue5 1 3 4 5 10) (by decide)
theorem s16217 (h : Rules v units) : v a119 = true → v a275 = true → v a346 = true → False := h (.noTrue5 1 3 4 5 11) (by decide)
theorem s16218 (h : Rules v units) : v a119 = true → v a275 = true → v a347 = true → False := h (.noTrue5 1 3 4 5 12) (by decide)
theorem s16225 (h : Rules v units) : v a119 = true → v a276 = true → v a354 = true → False := h (.noTrue5 1 3 4 6 10) (by decide)
theorem s16226 (h : Rules v units) : v a119 = true → v a276 = true → v a355 = true → False := h (.noTrue5 1 3 4 6 11) (by decide)
theorem s16227 (h : Rules v units) : v a119 = true → v a276 = true → v a356 = true → False := h (.noTrue5 1 3 4 6 12) (by decide)
theorem s16233 (h : Rules v units) : v a119 = true → v a277 = true → v a362 = true → False := h (.noTrue5 1 3 4 7 10) (by decide)
theorem s16239 (h : Rules v units) : v a119 = true → v a278 = true → v a368 = true → False := h (.noTrue5 1 3 4 8 9) (by decide)
theorem s16247 (h : Rules v units) : v a119 = true → v a279 = true → v a376 = true → False := h (.noTrue5 1 3 4 9 11) (by decide)
theorem s16257 (h : Rules v units) : v a119 = true → v a281 = true → v a386 = true → False := h (.noTrue5 1 3 4 11 12) (by decide)
theorem s16270 (h : Rules v units) : v a120 = true → v a286 = true → v a399 = true → False := h (.noTrue5 1 3 5 6 10) (by decide)
theorem s16271 (h : Rules v units) : v a120 = true → v a286 = true → v a400 = true → False := h (.noTrue5 1 3 5 6 11) (by decide)
theorem s16272 (h : Rules v units) : v a120 = true → v a286 = true → v a401 = true → False := h (.noTrue5 1 3 5 6 12) (by decide)
theorem s16278 (h : Rules v units) : v a120 = true → v a287 = true → v a407 = true → False := h (.noTrue5 1 3 5 7 10) (by decide)
theorem s16292 (h : Rules v units) : v a120 = true → v a289 = true → v a421 = true → False := h (.noTrue5 1 3 5 9 11) (by decide)
theorem s16302 (h : Rules v units) : v a120 = true → v a291 = true → v a431 = true → False := h (.noTrue5 1 3 5 11 12) (by decide)
theorem s16328 (h : Rules v units) : v a121 = true → v a298 = true → v a457 = true → False := h (.noTrue5 1 3 6 9 11) (by decide)
theorem s16334 (h : Rules v units) : v a121 = true → v a299 = true → v a463 = true → False := h (.noTrue5 1 3 6 10 12) (by decide)
theorem s16338 (h : Rules v units) : v a121 = true → v a300 = true → v a467 = true → False := h (.noTrue5 1 3 6 11 12) (by decide)
theorem s16348 (h : Rules v units) : v a122 = true → v a305 = true → v a477 = true → False := h (.noTrue5 1 3 7 8 9) (by decide)
theorem s16356 (h : Rules v units) : v a122 = true → v a306 = true → v a485 = true → False := h (.noTrue5 1 3 7 9 11) (by decide)
theorem s16362 (h : Rules v units) : v a122 = true → v a307 = true → v a491 = true → False := h (.noTrue5 1 3 7 10 12) (by decide)
theorem s16366 (h : Rules v units) : v a122 = true → v a308 = true → v a495 = true → False := h (.noTrue5 1 3 7 11 12) (by decide)
theorem s16412 (h : Rules v units) : v a125 = true → v a326 = true → v a541 = true → False := h (.noTrue5 1 3 10 11 12) (by decide)
theorem s16435 (h : Rules v units) : v a131 = true → v a341 = true → v a399 = true → False := h (.noTrue5 1 4 5 6 10) (by decide)
theorem s16449 (h : Rules v units) : v a131 = true → v a343 = true → v a413 = true → False := h (.noTrue5 1 4 5 8 9) (by decide)
theorem s16493 (h : Rules v units) : v a132 = true → v a353 = true → v a457 = true → False := h (.noTrue5 1 4 6 9 11) (by decide)
theorem s16499 (h : Rules v units) : v a132 = true → v a354 = true → v a463 = true → False := h (.noTrue5 1 4 6 10 12) (by decide)
theorem s16521 (h : Rules v units) : v a133 = true → v a361 = true → v a485 = true → False := h (.noTrue5 1 4 7 9 11) (by decide)
theorem s16613 (h : Rules v units) : v a142 = true → v a398 = true → v a457 = true → False := h (.noTrue5 1 5 6 9 11) (by decide)
theorem s16619 (h : Rules v units) : v a142 = true → v a399 = true → v a463 = true → False := h (.noTrue5 1 5 6 10 12) (by decide)
theorem s16623 (h : Rules v units) : v a142 = true → v a400 = true → v a467 = true → False := h (.noTrue5 1 5 6 11 12) (by decide)
theorem s16641 (h : Rules v units) : v a143 = true → v a406 = true → v a485 = true → False := h (.noTrue5 1 5 7 9 11) (by decide)
theorem s16647 (h : Rules v units) : v a143 = true → v a407 = true → v a491 = true → False := h (.noTrue5 1 5 7 10 12) (by decide)
theorem s16651 (h : Rules v units) : v a143 = true → v a408 = true → v a495 = true → False := h (.noTrue5 1 5 7 11 12) (by decide)
theorem s16697 (h : Rules v units) : v a146 = true → v a426 = true → v a541 = true → False := h (.noTrue5 1 5 10 11 12) (by decide)
theorem s16985 (h : Rules v units) : v a198 = true → v a286 = true → v a399 = true → False := h (.noTrue5 2 3 5 6 10) (by decide)
theorem s16986 (h : Rules v units) : v a198 = true → v a286 = true → v a400 = true → False := h (.noTrue5 2 3 5 6 11) (by decide)
theorem s16987 (h : Rules v units) : v a198 = true → v a286 = true → v a401 = true → False := h (.noTrue5 2 3 5 6 12) (by decide)
theorem s16993 (h : Rules v units) : v a198 = true → v a287 = true → v a407 = true → False := h (.noTrue5 2 3 5 7 10) (by decide)
theorem s16994 (h : Rules v units) : v a198 = true → v a287 = true → v a408 = true → False := h (.noTrue5 2 3 5 7 11) (by decide)
theorem s16999 (h : Rules v units) : v a198 = true → v a288 = true → v a413 = true → False := h (.noTrue5 2 3 5 8 9) (by decide)
theorem s17006 (h : Rules v units) : v a198 = true → v a289 = true → v a420 = true → False := h (.noTrue5 2 3 5 9 10) (by decide)
theorem s17007 (h : Rules v units) : v a198 = true → v a289 = true → v a421 = true → False := h (.noTrue5 2 3 5 9 11) (by decide)
theorem s17013 (h : Rules v units) : v a198 = true → v a290 = true → v a427 = true → False := h (.noTrue5 2 3 5 10 12) (by decide)
theorem s17017 (h : Rules v units) : v a198 = true → v a291 = true → v a431 = true → False := h (.noTrue5 2 3 5 11 12) (by decide)
theorem s17043 (h : Rules v units) : v a199 = true → v a298 = true → v a457 = true → False := h (.noTrue5 2 3 6 9 11) (by decide)
theorem s17049 (h : Rules v units) : v a199 = true → v a299 = true → v a463 = true → False := h (.noTrue5 2 3 6 10 12) (by decide)
theorem s17053 (h : Rules v units) : v a199 = true → v a300 = true → v a467 = true → False := h (.noTrue5 2 3 6 11 12) (by decide)
theorem s17063 (h : Rules v units) : v a200 = true → v a305 = true → v a477 = true → False := h (.noTrue5 2 3 7 8 9) (by decide)
theorem s17070 (h : Rules v units) : v a200 = true → v a306 = true → v a484 = true → False := h (.noTrue5 2 3 7 9 10) (by decide)
theorem s17071 (h : Rules v units) : v a200 = true → v a306 = true → v a485 = true → False := h (.noTrue5 2 3 7 9 11) (by decide)
theorem s17077 (h : Rules v units) : v a200 = true → v a307 = true → v a491 = true → False := h (.noTrue5 2 3 7 10 12) (by decide)
theorem s17081 (h : Rules v units) : v a200 = true → v a308 = true → v a495 = true → False := h (.noTrue5 2 3 7 11 12) (by decide)
theorem s17127 (h : Rules v units) : v a203 = true → v a326 = true → v a541 = true → False := h (.noTrue5 2 3 10 11 12) (by decide)
theorem s17150 (h : Rules v units) : v a209 = true → v a341 = true → v a399 = true → False := h (.noTrue5 2 4 5 6 10) (by decide)
theorem s17158 (h : Rules v units) : v a209 = true → v a342 = true → v a407 = true → False := h (.noTrue5 2 4 5 7 10) (by decide)
theorem s17164 (h : Rules v units) : v a209 = true → v a343 = true → v a413 = true → False := h (.noTrue5 2 4 5 8 9) (by decide)
theorem s17172 (h : Rules v units) : v a209 = true → v a344 = true → v a421 = true → False := h (.noTrue5 2 4 5 9 11) (by decide)
theorem s17208 (h : Rules v units) : v a210 = true → v a353 = true → v a457 = true → False := h (.noTrue5 2 4 6 9 11) (by decide)
theorem s17214 (h : Rules v units) : v a210 = true → v a354 = true → v a463 = true → False := h (.noTrue5 2 4 6 10 12) (by decide)
theorem s17218 (h : Rules v units) : v a210 = true → v a355 = true → v a467 = true → False := h (.noTrue5 2 4 6 11 12) (by decide)
theorem s17228 (h : Rules v units) : v a211 = true → v a360 = true → v a477 = true → False := h (.noTrue5 2 4 7 8 9) (by decide)
theorem s17236 (h : Rules v units) : v a211 = true → v a361 = true → v a485 = true → False := h (.noTrue5 2 4 7 9 11) (by decide)
theorem s17246 (h : Rules v units) : v a211 = true → v a363 = true → v a495 = true → False := h (.noTrue5 2 4 7 11 12) (by decide)
theorem s17262 (h : Rules v units) : v a212 = true → v a369 = true → v a511 = true → False := h (.noTrue5 2 4 8 10 11) (by decide)
theorem s17292 (h : Rules v units) : v a214 = true → v a381 = true → v a541 = true → False := h (.noTrue5 2 4 10 11 12) (by decide)
theorem s17328 (h : Rules v units) : v a220 = true → v a398 = true → v a457 = true → False := h (.noTrue5 2 5 6 9 11) (by decide)
theorem s17334 (h : Rules v units) : v a220 = true → v a399 = true → v a463 = true → False := h (.noTrue5 2 5 6 10 12) (by decide)
theorem s17338 (h : Rules v units) : v a220 = true → v a400 = true → v a467 = true → False := h (.noTrue5 2 5 6 11 12) (by decide)
theorem s17356 (h : Rules v units) : v a221 = true → v a406 = true → v a485 = true → False := h (.noTrue5 2 5 7 9 11) (by decide)
theorem s17397 (h : Rules v units) : v a223 = true → v a420 = true → v a526 = true → False := h (.noTrue5 2 5 9 10 11) (by decide)
theorem s17407 (h : Rules v units) : v a223 = true → v a422 = true → v a536 = true → False := h (.noTrue5 2 5 9 12 14) (by decide)
theorem s17412 (h : Rules v units) : v a224 = true → v a426 = true → v a541 = true → False := h (.noTrue5 2 5 10 11 12) (by decide)
theorem s17425 (h : Rules v units) : v a225 = true → v a432 = true → v a554 = true → False := h (.noTrue5 2 5 11 13 14) (by decide)
theorem s17432 (h : Rules v units) : v a230 = true → v a441 = true → v a477 = true → False := h (.noTrue5 2 6 7 8 9) (by decide)
theorem s17496 (h : Rules v units) : v a233 = true → v a462 = true → v a541 = true → False := h (.noTrue5 2 6 10 11 12) (by decide)
theorem s17509 (h : Rules v units) : v a234 = true → v a468 = true → v a554 = true → False := h (.noTrue5 2 6 11 13 14) (by decide)
theorem s17645 (h : Rules v units) : v a275 = true → v a341 = true → v a399 = true → False := h (.noTrue5 3 4 5 6 10) (by decide)
theorem s17646 (h : Rules v units) : v a275 = true → v a341 = true → v a400 = true → False := h (.noTrue5 3 4 5 6 11) (by decide)
theorem s17647 (h : Rules v units) : v a275 = true → v a341 = true → v a401 = true → False := h (.noTrue5 3 4 5 6 12) (by decide)
theorem s17653 (h : Rules v units) : v a275 = true → v a342 = true → v a407 = true → False := h (.noTrue5 3 4 5 7 10) (by decide)
theorem s17654 (h : Rules v units) : v a275 = true → v a342 = true → v a408 = true → False := h (.noTrue5 3 4 5 7 11) (by decide)
theorem s17655 (h : Rules v units) : v a275 = true → v a342 = true → v a409 = true → False := h (.noTrue5 3 4 5 7 12) (by decide)
theorem s17659 (h : Rules v units) : v a275 = true → v a343 = true → v a413 = true → False := h (.noTrue5 3 4 5 8 9) (by decide)
theorem s17667 (h : Rules v units) : v a275 = true → v a344 = true → v a421 = true → False := h (.noTrue5 3 4 5 9 11) (by decide)
theorem s17672 (h : Rules v units) : v a275 = true → v a345 = true → v a426 = true → False := h (.noTrue5 3 4 5 10 11) (by decide)
theorem s17673 (h : Rules v units) : v a275 = true → v a345 = true → v a427 = true → False := h (.noTrue5 3 4 5 10 12) (by decide)
theorem s17677 (h : Rules v units) : v a275 = true → v a346 = true → v a431 = true → False := h (.noTrue5 3 4 5 11 12) (by decide)
theorem s17682 (h : Rules v units) : v a275 = true → v a347 = true → v a436 = true → False := h (.noTrue5 3 4 5 12 14) (by decide)
theorem s17703 (h : Rules v units) : v a276 = true → v a353 = true → v a457 = true → False := h (.noTrue5 3 4 6 9 11) (by decide)
theorem s17709 (h : Rules v units) : v a276 = true → v a354 = true → v a463 = true → False := h (.noTrue5 3 4 6 10 12) (by decide)
theorem s17713 (h : Rules v units) : v a276 = true → v a355 = true → v a467 = true → False := h (.noTrue5 3 4 6 11 12) (by decide)
theorem s17723 (h : Rules v units) : v a277 = true → v a360 = true → v a477 = true → False := h (.noTrue5 3 4 7 8 9) (by decide)
theorem s17731 (h : Rules v units) : v a277 = true → v a361 = true → v a485 = true → False := h (.noTrue5 3 4 7 9 11) (by decide)
theorem s17736 (h : Rules v units) : v a277 = true → v a362 = true → v a490 = true → False := h (.noTrue5 3 4 7 10 11) (by decide)
theorem s17737 (h : Rules v units) : v a277 = true → v a362 = true → v a491 = true → False := h (.noTrue5 3 4 7 10 12) (by decide)
theorem s17738 (h : Rules v units) : v a277 = true → v a362 = true → v a492 = true → False := h (.noTrue5 3 4 7 10 13) (by decide)
theorem s17741 (h : Rules v units) : v a277 = true → v a363 = true → v a495 = true → False := h (.noTrue5 3 4 7 11 12) (by decide)
theorem s17757 (h : Rules v units) : v a278 = true → v a369 = true → v a511 = true → False := h (.noTrue5 3 4 8 10 11) (by decide)
theorem s17772 (h : Rules v units) : v a279 = true → v a375 = true → v a526 = true → False := h (.noTrue5 3 4 9 10 11) (by decide)
theorem s17782 (h : Rules v units) : v a279 = true → v a377 = true → v a536 = true → False := h (.noTrue5 3 4 9 12 14) (by decide)
theorem s17787 (h : Rules v units) : v a280 = true → v a381 = true → v a541 = true → False := h (.noTrue5 3 4 10 11 12) (by decide)
theorem s17800 (h : Rules v units) : v a281 = true → v a387 = true → v a554 = true → False := h (.noTrue5 3 4 11 13 14) (by decide)
theorem s17823 (h : Rules v units) : v a286 = true → v a398 = true → v a457 = true → False := h (.noTrue5 3 5 6 9 11) (by decide)
theorem s17829 (h : Rules v units) : v a286 = true → v a399 = true → v a463 = true → False := h (.noTrue5 3 5 6 10 12) (by decide)
theorem s17833 (h : Rules v units) : v a286 = true → v a400 = true → v a467 = true → False := h (.noTrue5 3 5 6 11 12) (by decide)
theorem s17851 (h : Rules v units) : v a287 = true → v a406 = true → v a485 = true → False := h (.noTrue5 3 5 7 9 11) (by decide)
theorem s17857 (h : Rules v units) : v a287 = true → v a407 = true → v a491 = true → False := h (.noTrue5 3 5 7 10 12) (by decide)
theorem s17861 (h : Rules v units) : v a287 = true → v a408 = true → v a495 = true → False := h (.noTrue5 3 5 7 11 12) (by decide)
theorem s17877 (h : Rules v units) : v a288 = true → v a414 = true → v a511 = true → False := h (.noTrue5 3 5 8 10 11) (by decide)
theorem s17892 (h : Rules v units) : v a289 = true → v a420 = true → v a526 = true → False := h (.noTrue5 3 5 9 10 11) (by decide)
theorem s17902 (h : Rules v units) : v a289 = true → v a422 = true → v a536 = true → False := h (.noTrue5 3 5 9 12 14) (by decide)
theorem s17907 (h : Rules v units) : v a290 = true → v a426 = true → v a541 = true → False := h (.noTrue5 3 5 10 11 12) (by decide)
theorem s17918 (h : Rules v units) : v a291 = true → v a431 = true → v a552 = true → False := h (.noTrue5 3 5 11 12 14) (by decide)
theorem s17920 (h : Rules v units) : v a291 = true → v a432 = true → v a554 = true → False := h (.noTrue5 3 5 11 13 14) (by decide)
theorem s17927 (h : Rules v units) : v a296 = true → v a441 = true → v a477 = true → False := h (.noTrue5 3 6 7 8 9) (by decide)
theorem s17976 (h : Rules v units) : v a298 = true → v a456 = true → v a526 = true → False := h (.noTrue5 3 6 9 10 11) (by decide)
theorem s17986 (h : Rules v units) : v a298 = true → v a458 = true → v a536 = true → False := h (.noTrue5 3 6 9 12 14) (by decide)
theorem s17991 (h : Rules v units) : v a299 = true → v a462 = true → v a541 = true → False := h (.noTrue5 3 6 10 11 12) (by decide)
theorem s17997 (h : Rules v units) : v a299 = true → v a463 = true → v a547 = true → False := h (.noTrue5 3 6 10 12 15) (by decide)
theorem s18002 (h : Rules v units) : v a300 = true → v a467 = true → v a552 = true → False := h (.noTrue5 3 6 11 12 14) (by decide)
theorem s18003 (h : Rules v units) : v a300 = true → v a467 = true → v a553 = true → False := h (.noTrue5 3 6 11 12 15) (by decide)
theorem s18004 (h : Rules v units) : v a300 = true → v a468 = true → v a554 = true → False := h (.noTrue5 3 6 11 13 14) (by decide)
theorem s18006 (h : Rules v units) : v a300 = true → v a469 = true → v a556 = true → False := h (.noTrue5 3 6 11 14 15) (by decide)
theorem s18007 (h : Rules v units) : v a301 = true → v a471 = true → v a557 = true → False := h (.noTrue5 3 6 12 13 14) (by decide)
theorem s18009 (h : Rules v units) : v a301 = true → v a472 = true → v a559 = true → False := h (.noTrue5 3 6 12 14 15) (by decide)
theorem s18123 (h : Rules v units) : v a326 = true → v a541 = true → v a552 = true → False := h (.noTrue5 3 10 11 12 14) (by decide)
theorem s18124 (h : Rules v units) : v a326 = true → v a541 = true → v a553 = true → False := h (.noTrue5 3 10 11 12 15) (by decide)
theorem s18125 (h : Rules v units) : v a326 = true → v a542 = true → v a554 = true → False := h (.noTrue5 3 10 11 13 14) (by decide)
theorem s18128 (h : Rules v units) : v a327 = true → v a545 = true → v a557 = true → False := h (.noTrue5 3 10 12 13 14) (by decide)
theorem s18134 (h : Rules v units) : v a331 = true → v a552 = true → v a559 = true → False := h (.noTrue5 3 11 12 14 15) (by decide)
theorem s18136 (h : Rules v units) : v a335 = true → v a557 = true → v a560 = true → False := h (.noTrue5 3 12 13 14 15) (by decide)
theorem s18153 (h : Rules v units) : v a341 = true → v a398 = true → v a457 = true → False := h (.noTrue5 4 5 6 9 11) (by decide)
theorem s18163 (h : Rules v units) : v a341 = true → v a400 = true → v a467 = true → False := h (.noTrue5 4 5 6 11 12) (by decide)
theorem s18173 (h : Rules v units) : v a342 = true → v a405 = true → v a477 = true → False := h (.noTrue5 4 5 7 8 9) (by decide)
theorem s18181 (h : Rules v units) : v a342 = true → v a406 = true → v a485 = true → False := h (.noTrue5 4 5 7 9 11) (by decide)
theorem s18186 (h : Rules v units) : v a342 = true → v a407 = true → v a490 = true → False := h (.noTrue5 4 5 7 10 11) (by decide)
theorem s18191 (h : Rules v units) : v a342 = true → v a408 = true → v a495 = true → False := h (.noTrue5 4 5 7 11 12) (by decide)
theorem s18207 (h : Rules v units) : v a343 = true → v a414 = true → v a511 = true → False := h (.noTrue5 4 5 8 10 11) (by decide)
theorem s18222 (h : Rules v units) : v a344 = true → v a420 = true → v a526 = true → False := h (.noTrue5 4 5 9 10 11) (by decide)
theorem s18232 (h : Rules v units) : v a344 = true → v a422 = true → v a536 = true → False := h (.noTrue5 4 5 9 12 14) (by decide)
theorem s18237 (h : Rules v units) : v a345 = true → v a426 = true → v a541 = true → False := h (.noTrue5 4 5 10 11 12) (by decide)
theorem s18249 (h : Rules v units) : v a346 = true → v a431 = true → v a553 = true → False := h (.noTrue5 4 5 11 12 15) (by decide)
theorem s18250 (h : Rules v units) : v a346 = true → v a432 = true → v a554 = true → False := h (.noTrue5 4 5 11 13 14) (by decide)
theorem s18257 (h : Rules v units) : v a351 = true → v a441 = true → v a477 = true → False := h (.noTrue5 4 6 7 8 9) (by decide)
theorem s18306 (h : Rules v units) : v a353 = true → v a456 = true → v a526 = true → False := h (.noTrue5 4 6 9 10 11) (by decide)
theorem s18316 (h : Rules v units) : v a353 = true → v a458 = true → v a536 = true → False := h (.noTrue5 4 6 9 12 14) (by decide)
theorem s18321 (h : Rules v units) : v a354 = true → v a462 = true → v a541 = true → False := h (.noTrue5 4 6 10 11 12) (by decide)
theorem s18332 (h : Rules v units) : v a355 = true → v a467 = true → v a552 = true → False := h (.noTrue5 4 6 11 12 14) (by decide)
theorem s18333 (h : Rules v units) : v a355 = true → v a467 = true → v a553 = true → False := h (.noTrue5 4 6 11 12 15) (by decide)
theorem s18334 (h : Rules v units) : v a355 = true → v a468 = true → v a554 = true → False := h (.noTrue5 4 6 11 13 14) (by decide)
theorem s18453 (h : Rules v units) : v a381 = true → v a541 = true → v a552 = true → False := h (.noTrue5 4 10 11 12 14) (by decide)
theorem s18454 (h : Rules v units) : v a381 = true → v a541 = true → v a553 = true → False := h (.noTrue5 4 10 11 12 15) (by decide)
theorem s18455 (h : Rules v units) : v a381 = true → v a542 = true → v a554 = true → False := h (.noTrue5 4 10 11 13 14) (by decide)
theorem s18464 (h : Rules v units) : v a386 = true → v a552 = true → v a559 = true → False := h (.noTrue5 4 11 12 14 15) (by decide)
theorem s18466 (h : Rules v units) : v a390 = true → v a557 = true → v a560 = true → False := h (.noTrue5 4 12 13 14 15) (by decide)
theorem s18467 (h : Rules v units) : v a396 = true → v a441 = true → v a477 = true → False := h (.noTrue5 5 6 7 8 9) (by decide)
theorem s18501 (h : Rules v units) : v a397 = true → v a450 = true → v a511 = true → False := h (.noTrue5 5 6 8 10 11) (by decide)
theorem s18513 (h : Rules v units) : v a397 = true → v a453 = true → v a523 = true → False := h (.noTrue5 5 6 8 13 14) (by decide)
theorem s18516 (h : Rules v units) : v a398 = true → v a456 = true → v a526 = true → False := h (.noTrue5 5 6 9 10 11) (by decide)
theorem s18526 (h : Rules v units) : v a398 = true → v a458 = true → v a536 = true → False := h (.noTrue5 5 6 9 12 14) (by decide)
theorem s18531 (h : Rules v units) : v a399 = true → v a462 = true → v a541 = true → False := h (.noTrue5 5 6 10 11 12) (by decide)
theorem s18537 (h : Rules v units) : v a399 = true → v a463 = true → v a547 = true → False := h (.noTrue5 5 6 10 12 15) (by decide)
theorem s18542 (h : Rules v units) : v a400 = true → v a467 = true → v a552 = true → False := h (.noTrue5 5 6 11 12 14) (by decide)
theorem s18543 (h : Rules v units) : v a400 = true → v a467 = true → v a553 = true → False := h (.noTrue5 5 6 11 12 15) (by decide)
theorem s18544 (h : Rules v units) : v a400 = true → v a468 = true → v a554 = true → False := h (.noTrue5 5 6 11 13 14) (by decide)
theorem s18546 (h : Rules v units) : v a400 = true → v a469 = true → v a556 = true → False := h (.noTrue5 5 6 11 14 15) (by decide)
theorem s18549 (h : Rules v units) : v a401 = true → v a472 = true → v a559 = true → False := h (.noTrue5 5 6 12 14 15) (by decide)
theorem s18647 (h : Rules v units) : v a420 = true → v a527 = true → v a546 = true → False := h (.noTrue5 5 9 10 12 14) (by decide)
theorem s18660 (h : Rules v units) : v a422 = true → v a536 = true → v a559 = true → False := h (.noTrue5 5 9 12 14 15) (by decide)
theorem s18663 (h : Rules v units) : v a426 = true → v a541 = true → v a552 = true → False := h (.noTrue5 5 10 11 12 14) (by decide)
theorem s18664 (h : Rules v units) : v a426 = true → v a541 = true → v a553 = true → False := h (.noTrue5 5 10 11 12 15) (by decide)
theorem s18665 (h : Rules v units) : v a426 = true → v a542 = true → v a554 = true → False := h (.noTrue5 5 10 11 13 14) (by decide)
theorem s18668 (h : Rules v units) : v a427 = true → v a545 = true → v a557 = true → False := h (.noTrue5 5 10 12 13 14) (by decide)
theorem s18671 (h : Rules v units) : v a428 = true → v a548 = true → v a560 = true → False := h (.noTrue5 5 10 13 14 15) (by decide)
theorem s18674 (h : Rules v units) : v a431 = true → v a552 = true → v a559 = true → False := h (.noTrue5 5 11 12 14 15) (by decide)
theorem s18676 (h : Rules v units) : v a435 = true → v a557 = true → v a560 = true → False := h (.noTrue5 5 12 13 14 15) (by decide)
theorem s18677 (h : Rules v units) : v a441 = true → v a477 = true → v a505 = true → False := h (.noTrue5 6 7 8 9 10) (by decide)
theorem s18678 (h : Rules v units) : v a441 = true → v a477 = true → v a506 = true → False := h (.noTrue5 6 7 8 9 11) (by decide)
theorem s18679 (h : Rules v units) : v a441 = true → v a477 = true → v a507 = true → False := h (.noTrue5 6 7 8 9 12) (by decide)
theorem s18683 (h : Rules v units) : v a441 = true → v a478 = true → v a511 = true → False := h (.noTrue5 6 7 8 10 11) (by decide)
theorem s18684 (h : Rules v units) : v a441 = true → v a478 = true → v a512 = true → False := h (.noTrue5 6 7 8 10 12) (by decide)
theorem s18688 (h : Rules v units) : v a441 = true → v a479 = true → v a516 = true → False := h (.noTrue5 6 7 8 11 12) (by decide)
theorem s18689 (h : Rules v units) : v a441 = true → v a479 = true → v a517 = true → False := h (.noTrue5 6 7 8 11 13) (by decide)
theorem s18693 (h : Rules v units) : v a441 = true → v a480 = true → v a521 = true → False := h (.noTrue5 6 7 8 12 14) (by decide)
theorem s18695 (h : Rules v units) : v a441 = true → v a481 = true → v a523 = true → False := h (.noTrue5 6 7 8 13 14) (by decide)
theorem s18696 (h : Rules v units) : v a441 = true → v a481 = true → v a524 = true → False := h (.noTrue5 6 7 8 13 15) (by decide)
theorem s18697 (h : Rules v units) : v a441 = true → v a482 = true → v a525 = true → False := h (.noTrue5 6 7 8 14 15) (by decide)
theorem s18698 (h : Rules v units) : v a442 = true → v a484 = true → v a526 = true → False := h (.noTrue5 6 7 9 10 11) (by decide)
theorem s18703 (h : Rules v units) : v a442 = true → v a485 = true → v a531 = true → False := h (.noTrue5 6 7 9 11 12) (by decide)
theorem s18704 (h : Rules v units) : v a442 = true → v a485 = true → v a532 = true → False := h (.noTrue5 6 7 9 11 13) (by decide)
theorem s18705 (h : Rules v units) : v a442 = true → v a485 = true → v a533 = true → False := h (.noTrue5 6 7 9 11 14) (by decide)
theorem s18706 (h : Rules v units) : v a442 = true → v a485 = true → v a534 = true → False := h (.noTrue5 6 7 9 11 15) (by decide)
theorem s18708 (h : Rules v units) : v a442 = true → v a486 = true → v a536 = true → False := h (.noTrue5 6 7 9 12 14) (by decide)
theorem s18710 (h : Rules v units) : v a442 = true → v a487 = true → v a538 = true → False := h (.noTrue5 6 7 9 13 14) (by decide)
theorem s18713 (h : Rules v units) : v a443 = true → v a490 = true → v a541 = true → False := h (.noTrue5 6 7 10 11 12) (by decide)
theorem s18719 (h : Rules v units) : v a443 = true → v a491 = true → v a547 = true → False := h (.noTrue5 6 7 10 12 15) (by decide)
theorem s18720 (h : Rules v units) : v a443 = true → v a492 = true → v a548 = true → False := h (.noTrue5 6 7 10 13 14) (by decide)
theorem s18724 (h : Rules v units) : v a444 = true → v a495 = true → v a552 = true → False := h (.noTrue5 6 7 11 12 14) (by decide)
theorem s18725 (h : Rules v units) : v a444 = true → v a495 = true → v a553 = true → False := h (.noTrue5 6 7 11 12 15) (by decide)
theorem s18726 (h : Rules v units) : v a444 = true → v a496 = true → v a554 = true → False := h (.noTrue5 6 7 11 13 14) (by decide)
theorem s18728 (h : Rules v units) : v a444 = true → v a497 = true → v a556 = true → False := h (.noTrue5 6 7 11 14 15) (by decide)
theorem s18731 (h : Rules v units) : v a445 = true → v a500 = true → v a559 = true → False := h (.noTrue5 6 7 12 14 15) (by decide)
theorem s18732 (h : Rules v units) : v a446 = true → v a502 = true → v a560 = true → False := h (.noTrue5 6 7 13 14 15) (by decide)
theorem s18773 (h : Rules v units) : v a456 = true → v a527 = true → v a546 = true → False := h (.noTrue5 6 9 10 12 14) (by decide)
theorem s18775 (h : Rules v units) : v a456 = true → v a528 = true → v a548 = true → False := h (.noTrue5 6 9 10 13 14) (by decide)
theorem s18786 (h : Rules v units) : v a458 = true → v a536 = true → v a559 = true → False := h (.noTrue5 6 9 12 14 15) (by decide)
theorem s18787 (h : Rules v units) : v a459 = true → v a538 = true → v a560 = true → False := h (.noTrue5 6 9 13 14 15) (by decide)
theorem s18789 (h : Rules v units) : v a462 = true → v a541 = true → v a552 = true → False := h (.noTrue5 6 10 11 12 14) (by decide)
theorem s18790 (h : Rules v units) : v a462 = true → v a541 = true → v a553 = true → False := h (.noTrue5 6 10 11 12 15) (by decide)
theorem s18791 (h : Rules v units) : v a462 = true → v a542 = true → v a554 = true → False := h (.noTrue5 6 10 11 13 14) (by decide)
theorem s18794 (h : Rules v units) : v a463 = true → v a545 = true → v a557 = true → False := h (.noTrue5 6 10 12 13 14) (by decide)
theorem s18796 (h : Rules v units) : v a463 = true → v a546 = true → v a559 = true → False := h (.noTrue5 6 10 12 14 15) (by decide)
theorem s18797 (h : Rules v units) : v a464 = true → v a548 = true → v a560 = true → False := h (.noTrue5 6 10 13 14 15) (by decide)
theorem s18800 (h : Rules v units) : v a467 = true → v a552 = true → v a559 = true → False := h (.noTrue5 6 11 12 14 15) (by decide)
theorem s18801 (h : Rules v units) : v a468 = true → v a554 = true → v a560 = true → False := h (.noTrue5 6 11 13 14 15) (by decide)
theorem s18802 (h : Rules v units) : v a471 = true → v a557 = true → v a560 = true → False := h (.noTrue5 6 12 13 14 15) (by decide)
theorem s18916 (h : Rules v units) : v a527 = true → v a546 = true → v a559 = true → False := h (.noTrue5 9 10 12 14 15) (by decide)
theorem s18917 (h : Rules v units) : v a528 = true → v a548 = true → v a560 = true → False := h (.noTrue5 9 10 13 14 15) (by decide)
theorem s18925 (h : Rules v units) : v a541 = true → v a552 = true → v a559 = true → False := h (.noTrue5 10 11 12 14 15) (by decide)
theorem s18926 (h : Rules v units) : v a542 = true → v a554 = true → v a560 = true → False := h (.noTrue5 10 11 13 14 15) (by decide)
theorem s18927 (h : Rules v units) : v a545 = true → v a557 = true → v a560 = true → False := h (.noTrue5 10 12 13 14 15) (by decide)
theorem s18929 (h : Rules v units) : v a1 = false → v a106 = false → v a197 = false → v a275 = false → False := h (.noFalse6 0 1 2 3 4 5) (by decide)
theorem s18931 (h : Rules v units) : v a1 = false → v a106 = false → v a197 = false → v a277 = false → False := h (.noFalse6 0 1 2 3 4 7) (by decide)
theorem s18932 (h : Rules v units) : v a1 = false → v a106 = false → v a197 = false → v a278 = false → False := h (.noFalse6 0 1 2 3 4 8) (by decide)
theorem s18937 (h : Rules v units) : v a1 = false → v a106 = false → v a197 = false → v a283 = false → False := h (.noFalse6 0 1 2 3 4 13) (by decide)
theorem s18938 (h : Rules v units) : v a1 = false → v a106 = false → v a197 = false → v a284 = false → False := h (.noFalse6 0 1 2 3 4 14) (by decide)
theorem s18939 (h : Rules v units) : v a1 = false → v a106 = false → v a197 = false → v a285 = false → False := h (.noFalse6 0 1 2 3 4 15) (by decide)
theorem s18941 (h : Rules v units) : v a1 = false → v a106 = false → v a198 = false → v a287 = false → False := h (.noFalse6 0 1 2 3 5 7) (by decide)
theorem s18950 (h : Rules v units) : v a1 = false → v a106 = false → v a199 = false → v a296 = false → False := h (.noFalse6 0 1 2 3 6 7) (by decide)
theorem s18996 (h : Rules v units) : v a1 = false → v a107 = false → v a209 = false → v a342 = false → False := h (.noFalse6 0 1 2 4 5 7) (by decide)
theorem s18997 (h : Rules v units) : v a1 = false → v a107 = false → v a209 = false → v a343 = false → False := h (.noFalse6 0 1 2 4 5 8) (by decide)
theorem s19002 (h : Rules v units) : v a1 = false → v a107 = false → v a209 = false → v a348 = false → False := h (.noFalse6 0 1 2 4 5 13) (by decide)
theorem s19003 (h : Rules v units) : v a1 = false → v a107 = false → v a209 = false → v a349 = false → False := h (.noFalse6 0 1 2 4 5 14) (by decide)
theorem s19004 (h : Rules v units) : v a1 = false → v a107 = false → v a209 = false → v a350 = false → False := h (.noFalse6 0 1 2 4 5 15) (by decide)
theorem s19005 (h : Rules v units) : v a1 = false → v a107 = false → v a210 = false → v a351 = false → False := h (.noFalse6 0 1 2 4 6 7) (by decide)
theorem s19014 (h : Rules v units) : v a1 = false → v a107 = false → v a211 = false → v a360 = false → False := h (.noFalse6 0 1 2 4 7 8) (by decide)
theorem s19019 (h : Rules v units) : v a1 = false → v a107 = false → v a211 = false → v a365 = false → False := h (.noFalse6 0 1 2 4 7 13) (by decide)
theorem s19020 (h : Rules v units) : v a1 = false → v a107 = false → v a211 = false → v a366 = false → False := h (.noFalse6 0 1 2 4 7 14) (by decide)
theorem s19021 (h : Rules v units) : v a1 = false → v a107 = false → v a211 = false → v a367 = false → False := h (.noFalse6 0 1 2 4 7 15) (by decide)
theorem s19026 (h : Rules v units) : v a1 = false → v a107 = false → v a212 = false → v a372 = false → False := h (.noFalse6 0 1 2 4 8 13) (by decide)
theorem s19027 (h : Rules v units) : v a1 = false → v a107 = false → v a212 = false → v a373 = false → False := h (.noFalse6 0 1 2 4 8 14) (by decide)
theorem s19028 (h : Rules v units) : v a1 = false → v a107 = false → v a212 = false → v a374 = false → False := h (.noFalse6 0 1 2 4 8 15) (by decide)
theorem s19037 (h : Rules v units) : v a1 = false → v a107 = false → v a214 = false → v a383 = false → False := h (.noFalse6 0 1 2 4 10 13) (by decide)
theorem s19047 (h : Rules v units) : v a1 = false → v a107 = false → v a217 = false → v a393 = false → False := h (.noFalse6 0 1 2 4 13 14) (by decide)
theorem s19048 (h : Rules v units) : v a1 = false → v a107 = false → v a217 = false → v a394 = false → False := h (.noFalse6 0 1 2 4 13 15) (by decide)
theorem s19049 (h : Rules v units) : v a1 = false → v a107 = false → v a218 = false → v a395 = false → False := h (.noFalse6 0 1 2 4 14 15) (by decide)
theorem s19050 (h : Rules v units) : v a1 = false → v a108 = false → v a220 = false → v a396 = false → False := h (.noFalse6 0 1 2 5 6 7) (by decide)
theorem s19071 (h : Rules v units) : v a1 = false → v a108 = false → v a222 = false → v a417 = false → False := h (.noFalse6 0 1 2 5 8 13) (by decide)
theorem s19072 (h : Rules v units) : v a1 = false → v a108 = false → v a222 = false → v a418 = false → False := h (.noFalse6 0 1 2 5 8 14) (by decide)
theorem s19073 (h : Rules v units) : v a1 = false → v a108 = false → v a222 = false → v a419 = false → False := h (.noFalse6 0 1 2 5 8 15) (by decide)
theorem s19082 (h : Rules v units) : v a1 = false → v a108 = false → v a224 = false → v a428 = false → False := h (.noFalse6 0 1 2 5 10 13) (by decide)
theorem s19092 (h : Rules v units) : v a1 = false → v a108 = false → v a227 = false → v a438 = false → False := h (.noFalse6 0 1 2 5 13 14) (by decide)
theorem s19093 (h : Rules v units) : v a1 = false → v a108 = false → v a227 = false → v a439 = false → False := h (.noFalse6 0 1 2 5 13 15) (by decide)
theorem s19094 (h : Rules v units) : v a1 = false → v a108 = false → v a228 = false → v a440 = false → False := h (.noFalse6 0 1 2 5 14 15) (by decide)
theorem s19135 (h : Rules v units) : v a1 = false → v a110 = false → v a239 = false → v a481 = false → False := h (.noFalse6 0 1 2 7 8 13) (by decide)
theorem s19137 (h : Rules v units) : v a1 = false → v a110 = false → v a239 = false → v a483 = false → False := h (.noFalse6 0 1 2 7 8 15) (by decide)
theorem s19146 (h : Rules v units) : v a1 = false → v a110 = false → v a241 = false → v a492 = false → False := h (.noFalse6 0 1 2 7 10 13) (by decide)
theorem s19156 (h : Rules v units) : v a1 = false → v a110 = false → v a244 = false → v a502 = false → False := h (.noFalse6 0 1 2 7 13 14) (by decide)
theorem s19157 (h : Rules v units) : v a1 = false → v a110 = false → v a244 = false → v a503 = false → False := h (.noFalse6 0 1 2 7 13 15) (by decide)
theorem s19158 (h : Rules v units) : v a1 = false → v a110 = false → v a245 = false → v a504 = false → False := h (.noFalse6 0 1 2 7 14 15) (by decide)
theorem s19167 (h : Rules v units) : v a1 = false → v a111 = false → v a248 = false → v a513 = false → False := h (.noFalse6 0 1 2 8 10 13) (by decide)
theorem s19177 (h : Rules v units) : v a1 = false → v a111 = false → v a251 = false → v a523 = false → False := h (.noFalse6 0 1 2 8 13 14) (by decide)
theorem s19178 (h : Rules v units) : v a1 = false → v a111 = false → v a251 = false → v a524 = false → False := h (.noFalse6 0 1 2 8 13 15) (by decide)
theorem s19179 (h : Rules v units) : v a1 = false → v a111 = false → v a252 = false → v a525 = false → False := h (.noFalse6 0 1 2 8 14 15) (by decide)
theorem s19214 (h : Rules v units) : v a1 = false → v a116 = false → v a272 = false → v a560 = false → False := h (.noFalse6 0 1 2 13 14 15) (by decide)
theorem s19217 (h : Rules v units) : v a2 = false → v a119 = false → v a275 = false → v a343 = false → False := h (.noFalse6 0 1 3 4 5 8) (by decide)
theorem s19222 (h : Rules v units) : v a2 = false → v a119 = false → v a275 = false → v a348 = false → False := h (.noFalse6 0 1 3 4 5 13) (by decide)
theorem s19223 (h : Rules v units) : v a2 = false → v a119 = false → v a275 = false → v a349 = false → False := h (.noFalse6 0 1 3 4 5 14) (by decide)
theorem s19234 (h : Rules v units) : v a2 = false → v a119 = false → v a277 = false → v a360 = false → False := h (.noFalse6 0 1 3 4 7 8) (by decide)
theorem s19246 (h : Rules v units) : v a2 = false → v a119 = false → v a278 = false → v a372 = false → False := h (.noFalse6 0 1 3 4 8 13) (by decide)
theorem s19268 (h : Rules v units) : v a2 = false → v a119 = false → v a283 = false → v a394 = false → False := h (.noFalse6 0 1 3 4 13 15) (by decide)
theorem s19355 (h : Rules v units) : v a2 = false → v a122 = false → v a305 = false → v a481 = false → False := h (.noFalse6 0 1 3 7 8 13) (by decide)
theorem s19366 (h : Rules v units) : v a2 = false → v a122 = false → v a307 = false → v a492 = false → False := h (.noFalse6 0 1 3 7 10 13) (by decide)
theorem s19456 (h : Rules v units) : v a3 = false → v a131 = false → v a343 = false → v a417 = false → False := h (.noFalse6 0 1 4 5 8 13) (by decide)
theorem s19552 (h : Rules v units) : v a3 = false → v a134 = false → v a369 = false → v a513 = false → False := h (.noFalse6 0 1 4 8 10 13) (by decide)
theorem s19559 (h : Rules v units) : v a3 = false → v a134 = false → v a371 = false → v a520 = false → False := h (.noFalse6 0 1 4 8 12 13) (by decide)
theorem s19562 (h : Rules v units) : v a3 = false → v a134 = false → v a372 = false → v a523 = false → False := h (.noFalse6 0 1 4 8 13 14) (by decide)
theorem s19563 (h : Rules v units) : v a3 = false → v a134 = false → v a372 = false → v a524 = false → False := h (.noFalse6 0 1 4 8 13 15) (by decide)
theorem s19564 (h : Rules v units) : v a3 = false → v a134 = false → v a373 = false → v a525 = false → False := h (.noFalse6 0 1 4 8 14 15) (by decide)
theorem s19599 (h : Rules v units) : v a3 = false → v a139 = false → v a393 = false → v a560 = false → False := h (.noFalse6 0 1 4 13 14 15) (by decide)
theorem s19663 (h : Rules v units) : v a4 = false → v a143 = false → v a411 = false → v a504 = false → False := h (.noFalse6 0 1 5 7 14 15) (by decide)
theorem s19672 (h : Rules v units) : v a4 = false → v a144 = false → v a414 = false → v a513 = false → False := h (.noFalse6 0 1 5 8 10 13) (by decide)
theorem s19682 (h : Rules v units) : v a4 = false → v a144 = false → v a417 = false → v a523 = false → False := h (.noFalse6 0 1 5 8 13 14) (by decide)
theorem s19719 (h : Rules v units) : v a4 = false → v a149 = false → v a438 = false → v a560 = false → False := h (.noFalse6 0 1 5 13 14 15) (by decide)
theorem s19812 (h : Rules v units) : v a6 = false → v a161 = false → v a478 = false → v a513 = false → False := h (.noFalse6 0 1 7 8 10 13) (by decide)
theorem s19822 (h : Rules v units) : v a6 = false → v a161 = false → v a481 = false → v a523 = false → False := h (.noFalse6 0 1 7 8 13 14) (by decide)
theorem s19823 (h : Rules v units) : v a6 = false → v a161 = false → v a481 = false → v a524 = false → False := h (.noFalse6 0 1 7 8 13 15) (by decide)
theorem s19859 (h : Rules v units) : v a6 = false → v a166 = false → v a502 = false → v a560 = false → False := h (.noFalse6 0 1 7 13 14 15) (by decide)
theorem s19885 (h : Rules v units) : v a7 = false → v a171 = false → v a516 = false → v a551 = false → False := h (.noFalse6 0 1 8 11 12 13) (by decide)
theorem s19894 (h : Rules v units) : v a7 = false → v a173 = false → v a523 = false → v a560 = false → False := h (.noFalse6 0 1 8 13 14 15) (by decide)
theorem s19939 (h : Rules v units) : v a15 = false → v a197 = false → v a275 = false → v a350 = false → False := h (.noFalse6 0 2 3 4 5 15) (by decide)
theorem s19956 (h : Rules v units) : v a15 = false → v a197 = false → v a277 = false → v a367 = false → False := h (.noFalse6 0 2 3 4 7 15) (by decide)
theorem s19961 (h : Rules v units) : v a15 = false → v a197 = false → v a278 = false → v a372 = false → False := h (.noFalse6 0 2 3 4 8 13) (by decide)
theorem s19962 (h : Rules v units) : v a15 = false → v a197 = false → v a278 = false → v a373 = false → False := h (.noFalse6 0 2 3 4 8 14) (by decide)
theorem s19963 (h : Rules v units) : v a15 = false → v a197 = false → v a278 = false → v a374 = false → False := h (.noFalse6 0 2 3 4 8 15) (by decide)
theorem s19972 (h : Rules v units) : v a15 = false → v a197 = false → v a280 = false → v a383 = false → False := h (.noFalse6 0 2 3 4 10 13) (by decide)
theorem s19982 (h : Rules v units) : v a15 = false → v a197 = false → v a283 = false → v a393 = false → False := h (.noFalse6 0 2 3 4 13 14) (by decide)
theorem s19984 (h : Rules v units) : v a15 = false → v a197 = false → v a284 = false → v a395 = false → False := h (.noFalse6 0 2 3 4 14 15) (by decide)
theorem s20017 (h : Rules v units) : v a15 = false → v a198 = false → v a290 = false → v a428 = false → False := h (.noFalse6 0 2 3 5 10 13) (by decide)
theorem s20171 (h : Rules v units) : v a16 = false → v a209 = false → v a343 = false → v a417 = false → False := h (.noFalse6 0 2 4 5 8 13) (by decide)
theorem s20267 (h : Rules v units) : v a16 = false → v a212 = false → v a369 = false → v a513 = false → False := h (.noFalse6 0 2 4 8 10 13) (by decide)
theorem s20277 (h : Rules v units) : v a16 = false → v a212 = false → v a372 = false → v a523 = false → False := h (.noFalse6 0 2 4 8 13 14) (by decide)
theorem s20278 (h : Rules v units) : v a16 = false → v a212 = false → v a372 = false → v a524 = false → False := h (.noFalse6 0 2 4 8 13 15) (by decide)
theorem s20314 (h : Rules v units) : v a16 = false → v a217 = false → v a393 = false → v a560 = false → False := h (.noFalse6 0 2 4 13 14 15) (by decide)
theorem s20387 (h : Rules v units) : v a17 = false → v a222 = false → v a414 = false → v a513 = false → False := h (.noFalse6 0 2 5 8 10 13) (by decide)
theorem s20397 (h : Rules v units) : v a17 = false → v a222 = false → v a417 = false → v a523 = false → False := h (.noFalse6 0 2 5 8 13 14) (by decide)
theorem s20398 (h : Rules v units) : v a17 = false → v a222 = false → v a417 = false → v a524 = false → False := h (.noFalse6 0 2 5 8 13 15) (by decide)
theorem s20399 (h : Rules v units) : v a17 = false → v a222 = false → v a418 = false → v a525 = false → False := h (.noFalse6 0 2 5 8 14 15) (by decide)
theorem s20527 (h : Rules v units) : v a19 = false → v a239 = false → v a478 = false → v a513 = false → False := h (.noFalse6 0 2 7 8 10 13) (by decide)
theorem s20534 (h : Rules v units) : v a19 = false → v a239 = false → v a480 = false → v a520 = false → False := h (.noFalse6 0 2 7 8 12 13) (by decide)
theorem s20537 (h : Rules v units) : v a19 = false → v a239 = false → v a481 = false → v a523 = false → False := h (.noFalse6 0 2 7 8 13 14) (by decide)
theorem s20538 (h : Rules v units) : v a19 = false → v a239 = false → v a481 = false → v a524 = false → False := h (.noFalse6 0 2 7 8 13 15) (by decide)
theorem s20600 (h : Rules v units) : v a20 = false → v a249 = false → v a516 = false → v a551 = false → False := h (.noFalse6 0 2 8 11 12 13) (by decide)
theorem s20609 (h : Rules v units) : v a20 = false → v a251 = false → v a523 = false → v a560 = false → False := h (.noFalse6 0 2 8 13 14 15) (by decide)
theorem s21212 (h : Rules v units) : v a40 = false → v a343 = false → v a414 = false → v a513 = false → False := h (.noFalse6 0 4 5 8 10 13) (by decide)
theorem s21222 (h : Rules v units) : v a40 = false → v a343 = false → v a417 = false → v a523 = false → False := h (.noFalse6 0 4 5 8 13 14) (by decide)
theorem s21223 (h : Rules v units) : v a40 = false → v a343 = false → v a417 = false → v a524 = false → False := h (.noFalse6 0 4 5 8 13 15) (by decide)
theorem s21224 (h : Rules v units) : v a40 = false → v a343 = false → v a418 = false → v a525 = false → False := h (.noFalse6 0 4 5 8 14 15) (by decide)
theorem s21352 (h : Rules v units) : v a42 = false → v a360 = false → v a478 = false → v a513 = false → False := h (.noFalse6 0 4 7 8 10 13) (by decide)
theorem s21362 (h : Rules v units) : v a42 = false → v a360 = false → v a481 = false → v a523 = false → False := h (.noFalse6 0 4 7 8 13 14) (by decide)
theorem s21363 (h : Rules v units) : v a42 = false → v a360 = false → v a481 = false → v a524 = false → False := h (.noFalse6 0 4 7 8 13 15) (by decide)
theorem s21374 (h : Rules v units) : v a42 = false → v a361 = false → v a486 = false → v a535 = false → False := h (.noFalse6 0 4 7 9 12 13) (by decide)
theorem s21377 (h : Rules v units) : v a42 = false → v a361 = false → v a487 = false → v a538 = false → False := h (.noFalse6 0 4 7 9 13 14) (by decide)
theorem s21425 (h : Rules v units) : v a43 = false → v a370 = false → v a516 = false → v a551 = false → False := h (.noFalse6 0 4 8 11 12 13) (by decide)
theorem s21434 (h : Rules v units) : v a43 = false → v a372 = false → v a523 = false → v a560 = false → False := h (.noFalse6 0 4 8 13 14 15) (by decide)
theorem s21445 (h : Rules v units) : v a44 = false → v a376 = false → v a531 = false → v a551 = false → False := h (.noFalse6 0 4 9 11 12 13) (by decide)
theorem s21562 (h : Rules v units) : v a52 = false → v a405 = false → v a478 = false → v a513 = false → False := h (.noFalse6 0 5 7 8 10 13) (by decide)
theorem s21572 (h : Rules v units) : v a52 = false → v a405 = false → v a481 = false → v a523 = false → False := h (.noFalse6 0 5 7 8 13 14) (by decide)
theorem s21573 (h : Rules v units) : v a52 = false → v a405 = false → v a481 = false → v a524 = false → False := h (.noFalse6 0 5 7 8 13 15) (by decide)
theorem s21635 (h : Rules v units) : v a53 = false → v a415 = false → v a516 = false → v a551 = false → False := h (.noFalse6 0 5 8 11 12 13) (by decide)
theorem s21644 (h : Rules v units) : v a53 = false → v a417 = false → v a523 = false → v a560 = false → False := h (.noFalse6 0 5 8 13 14 15) (by decide)
theorem s21655 (h : Rules v units) : v a54 = false → v a421 = false → v a531 = false → v a551 = false → False := h (.noFalse6 0 5 9 11 12 13) (by decide)
theorem s21828 (h : Rules v units) : v a70 = false → v a478 = false → v a513 = false → v a548 = false → False := h (.noFalse6 0 7 8 10 13 14) (by decide)
theorem s21829 (h : Rules v units) : v a70 = false → v a478 = false → v a513 = false → v a549 = false → False := h (.noFalse6 0 7 8 10 13 15) (by decide)
theorem s21840 (h : Rules v units) : v a70 = false → v a481 = false → v a523 = false → v a560 = false → False := h (.noFalse6 0 7 8 13 14 15) (by decide)
theorem s21886 (h : Rules v units) : v a78 = false → v a506 = false → v a531 = false → v a551 = false → False := h (.noFalse6 0 8 9 11 12 13) (by decide)
theorem s21896 (h : Rules v units) : v a79 = false → v a511 = false → v a541 = false → v a551 = false → False := h (.noFalse6 0 8 10 11 12 13) (by decide)
theorem s21933 (h : Rules v units) : v a106 = false → v a197 = false → v a275 = false → v a342 = false → False := h (.noFalse6 1 2 3 4 5 7) (by decide)
theorem s21934 (h : Rules v units) : v a106 = false → v a197 = false → v a275 = false → v a343 = false → False := h (.noFalse6 1 2 3 4 5 8) (by decide)
theorem s21939 (h : Rules v units) : v a106 = false → v a197 = false → v a275 = false → v a348 = false → False := h (.noFalse6 1 2 3 4 5 13) (by decide)
theorem s21940 (h : Rules v units) : v a106 = false → v a197 = false → v a275 = false → v a349 = false → False := h (.noFalse6 1 2 3 4 5 14) (by decide)
theorem s21942 (h : Rules v units) : v a106 = false → v a197 = false → v a276 = false → v a351 = false → False := h (.noFalse6 1 2 3 4 6 7) (by decide)
theorem s21951 (h : Rules v units) : v a106 = false → v a197 = false → v a277 = false → v a360 = false → False := h (.noFalse6 1 2 3 4 7 8) (by decide)
theorem s21956 (h : Rules v units) : v a106 = false → v a197 = false → v a277 = false → v a365 = false → False := h (.noFalse6 1 2 3 4 7 13) (by decide)
theorem s21957 (h : Rules v units) : v a106 = false → v a197 = false → v a277 = false → v a366 = false → False := h (.noFalse6 1 2 3 4 7 14) (by decide)
theorem s21963 (h : Rules v units) : v a106 = false → v a197 = false → v a278 = false → v a372 = false → False := h (.noFalse6 1 2 3 4 8 13) (by decide)
theorem s21987 (h : Rules v units) : v a106 = false → v a198 = false → v a286 = false → v a396 = false → False := h (.noFalse6 1 2 3 5 6 7) (by decide)
theorem s21996 (h : Rules v units) : v a106 = false → v a198 = false → v a287 = false → v a405 = false → False := h (.noFalse6 1 2 3 5 7 8) (by decide)
theorem s22008 (h : Rules v units) : v a106 = false → v a198 = false → v a288 = false → v a417 = false → False := h (.noFalse6 1 2 3 5 8 13) (by decide)
theorem s22083 (h : Rules v units) : v a106 = false → v a200 = false → v a307 = false → v a492 = false → False := h (.noFalse6 1 2 3 7 10 13) (by decide)
theorem s22104 (h : Rules v units) : v a106 = false → v a201 = false → v a314 = false → v a513 = false → False := h (.noFalse6 1 2 3 8 10 13) (by decide)
theorem s22114 (h : Rules v units) : v a106 = false → v a201 = false → v a317 = false → v a523 = false → False := h (.noFalse6 1 2 3 8 13 14) (by decide)
theorem s22173 (h : Rules v units) : v a107 = false → v a209 = false → v a343 = false → v a417 = false → False := h (.noFalse6 1 2 4 5 8 13) (by decide)
theorem s22269 (h : Rules v units) : v a107 = false → v a212 = false → v a369 = false → v a513 = false → False := h (.noFalse6 1 2 4 8 10 13) (by decide)
theorem s22279 (h : Rules v units) : v a107 = false → v a212 = false → v a372 = false → v a523 = false → False := h (.noFalse6 1 2 4 8 13 14) (by decide)
theorem s22280 (h : Rules v units) : v a107 = false → v a212 = false → v a372 = false → v a524 = false → False := h (.noFalse6 1 2 4 8 13 15) (by decide)
theorem s22281 (h : Rules v units) : v a107 = false → v a212 = false → v a373 = false → v a525 = false → False := h (.noFalse6 1 2 4 8 14 15) (by decide)
theorem s22368 (h : Rules v units) : v a108 = false → v a221 = false → v a407 = false → v a492 = false → False := h (.noFalse6 1 2 5 7 10 13) (by decide)
theorem s22389 (h : Rules v units) : v a108 = false → v a222 = false → v a414 = false → v a513 = false → False := h (.noFalse6 1 2 5 8 10 13) (by decide)
theorem s22396 (h : Rules v units) : v a108 = false → v a222 = false → v a416 = false → v a520 = false → False := h (.noFalse6 1 2 5 8 12 13) (by decide)
theorem s22399 (h : Rules v units) : v a108 = false → v a222 = false → v a417 = false → v a523 = false → False := h (.noFalse6 1 2 5 8 13 14) (by decide)
theorem s22400 (h : Rules v units) : v a108 = false → v a222 = false → v a417 = false → v a524 = false → False := h (.noFalse6 1 2 5 8 13 15) (by decide)
theorem s22401 (h : Rules v units) : v a108 = false → v a222 = false → v a418 = false → v a525 = false → False := h (.noFalse6 1 2 5 8 14 15) (by decide)
theorem s22473 (h : Rules v units) : v a109 = false → v a231 = false → v a450 = false → v a513 = false → False := h (.noFalse6 1 2 6 8 10 13) (by decide)
theorem s22529 (h : Rules v units) : v a110 = false → v a239 = false → v a478 = false → v a513 = false → False := h (.noFalse6 1 2 7 8 10 13) (by decide)
theorem s22539 (h : Rules v units) : v a110 = false → v a239 = false → v a481 = false → v a523 = false → False := h (.noFalse6 1 2 7 8 13 14) (by decide)
theorem s22540 (h : Rules v units) : v a110 = false → v a239 = false → v a481 = false → v a524 = false → False := h (.noFalse6 1 2 7 8 13 15) (by decide)
theorem s22541 (h : Rules v units) : v a110 = false → v a239 = false → v a482 = false → v a525 = false → False := h (.noFalse6 1 2 7 8 14 15) (by decide)
theorem s22551 (h : Rules v units) : v a110 = false → v a240 = false → v a486 = false → v a535 = false → False := h (.noFalse6 1 2 7 9 12 13) (by decide)
theorem s22554 (h : Rules v units) : v a110 = false → v a240 = false → v a487 = false → v a538 = false → False := h (.noFalse6 1 2 7 9 13 14) (by decide)
theorem s22602 (h : Rules v units) : v a111 = false → v a249 = false → v a516 = false → v a551 = false → False := h (.noFalse6 1 2 8 11 12 13) (by decide)
theorem s22611 (h : Rules v units) : v a111 = false → v a251 = false → v a523 = false → v a560 = false → False := h (.noFalse6 1 2 8 13 14 15) (by decide)
theorem s22884 (h : Rules v units) : v a120 = false → v a288 = false → v a414 = false → v a513 = false → False := h (.noFalse6 1 3 5 8 10 13) (by decide)
theorem s22894 (h : Rules v units) : v a120 = false → v a288 = false → v a417 = false → v a523 = false → False := h (.noFalse6 1 3 5 8 13 14) (by decide)
theorem s22922 (h : Rules v units) : v a120 = false → v a291 = false → v a431 = false → v a551 = false → False := h (.noFalse6 1 3 5 11 12 13) (by decide)
theorem s23024 (h : Rules v units) : v a122 = false → v a305 = false → v a478 = false → v a513 = false → False := h (.noFalse6 1 3 7 8 10 13) (by decide)
theorem s23046 (h : Rules v units) : v a122 = false → v a306 = false → v a486 = false → v a535 = false → False := h (.noFalse6 1 3 7 9 12 13) (by decide)
theorem s23106 (h : Rules v units) : v a123 = false → v a317 = false → v a523 = false → v a560 = false → False := h (.noFalse6 1 3 8 13 14 15) (by decide)
theorem s23214 (h : Rules v units) : v a131 = false → v a343 = false → v a414 = false → v a513 = false → False := h (.noFalse6 1 4 5 8 10 13) (by decide)
theorem s23221 (h : Rules v units) : v a131 = false → v a343 = false → v a416 = false → v a520 = false → False := h (.noFalse6 1 4 5 8 12 13) (by decide)
theorem s23224 (h : Rules v units) : v a131 = false → v a343 = false → v a417 = false → v a523 = false → False := h (.noFalse6 1 4 5 8 13 14) (by decide)
theorem s23225 (h : Rules v units) : v a131 = false → v a343 = false → v a417 = false → v a524 = false → False := h (.noFalse6 1 4 5 8 13 15) (by decide)
theorem s23239 (h : Rules v units) : v a131 = false → v a344 = false → v a423 = false → v a538 = false → False := h (.noFalse6 1 4 5 9 13 14) (by decide)
theorem s23252 (h : Rules v units) : v a131 = false → v a346 = false → v a431 = false → v a551 = false → False := h (.noFalse6 1 4 5 11 12 13) (by decide)
theorem s23354 (h : Rules v units) : v a133 = false → v a360 = false → v a478 = false → v a513 = false → False := h (.noFalse6 1 4 7 8 10 13) (by decide)
theorem s23364 (h : Rules v units) : v a133 = false → v a360 = false → v a481 = false → v a523 = false → False := h (.noFalse6 1 4 7 8 13 14) (by decide)
theorem s23365 (h : Rules v units) : v a133 = false → v a360 = false → v a481 = false → v a524 = false → False := h (.noFalse6 1 4 7 8 13 15) (by decide)
theorem s23366 (h : Rules v units) : v a133 = false → v a360 = false → v a482 = false → v a525 = false → False := h (.noFalse6 1 4 7 8 14 15) (by decide)
theorem s23376 (h : Rules v units) : v a133 = false → v a361 = false → v a486 = false → v a535 = false → False := h (.noFalse6 1 4 7 9 12 13) (by decide)
theorem s23379 (h : Rules v units) : v a133 = false → v a361 = false → v a487 = false → v a538 = false → False := h (.noFalse6 1 4 7 9 13 14) (by decide)
theorem s23427 (h : Rules v units) : v a134 = false → v a370 = false → v a516 = false → v a551 = false → False := h (.noFalse6 1 4 8 11 12 13) (by decide)
theorem s23436 (h : Rules v units) : v a134 = false → v a372 = false → v a523 = false → v a560 = false → False := h (.noFalse6 1 4 8 13 14 15) (by decide)
theorem s23564 (h : Rules v units) : v a143 = false → v a405 = false → v a478 = false → v a513 = false → False := h (.noFalse6 1 5 7 8 10 13) (by decide)
theorem s23574 (h : Rules v units) : v a143 = false → v a405 = false → v a481 = false → v a523 = false → False := h (.noFalse6 1 5 7 8 13 14) (by decide)
theorem s23575 (h : Rules v units) : v a143 = false → v a405 = false → v a481 = false → v a524 = false → False := h (.noFalse6 1 5 7 8 13 15) (by decide)
theorem s23586 (h : Rules v units) : v a143 = false → v a406 = false → v a486 = false → v a535 = false → False := h (.noFalse6 1 5 7 9 12 13) (by decide)
theorem s23637 (h : Rules v units) : v a144 = false → v a415 = false → v a516 = false → v a551 = false → False := h (.noFalse6 1 5 8 11 12 13) (by decide)
theorem s23646 (h : Rules v units) : v a144 = false → v a417 = false → v a523 = false → v a560 = false → False := h (.noFalse6 1 5 8 13 14 15) (by decide)
theorem s23830 (h : Rules v units) : v a161 = false → v a478 = false → v a513 = false → v a548 = false → False := h (.noFalse6 1 7 8 10 13 14) (by decide)
theorem s23831 (h : Rules v units) : v a161 = false → v a478 = false → v a513 = false → v a549 = false → False := h (.noFalse6 1 7 8 10 13 15) (by decide)
theorem s23842 (h : Rules v units) : v a161 = false → v a481 = false → v a523 = false → v a560 = false → False := h (.noFalse6 1 7 8 13 14 15) (by decide)
theorem s23888 (h : Rules v units) : v a169 = false → v a506 = false → v a531 = false → v a551 = false → False := h (.noFalse6 1 8 9 11 12 13) (by decide)
theorem s23898 (h : Rules v units) : v a170 = false → v a511 = false → v a541 = false → v a551 = false → False := h (.noFalse6 1 8 10 11 12 13) (by decide)
theorem s23934 (h : Rules v units) : v a197 = false → v a275 = false → v a341 = false → v a396 = false → False := h (.noFalse6 2 3 4 5 6 7) (by decide)
theorem s23943 (h : Rules v units) : v a197 = false → v a275 = false → v a342 = false → v a405 = false → False := h (.noFalse6 2 3 4 5 7 8) (by decide)
theorem s23948 (h : Rules v units) : v a197 = false → v a275 = false → v a342 = false → v a410 = false → False := h (.noFalse6 2 3 4 5 7 13) (by decide)
theorem s23949 (h : Rules v units) : v a197 = false → v a275 = false → v a342 = false → v a411 = false → False := h (.noFalse6 2 3 4 5 7 14) (by decide)
theorem s23950 (h : Rules v units) : v a197 = false → v a275 = false → v a342 = false → v a412 = false → False := h (.noFalse6 2 3 4 5 7 15) (by decide)
theorem s23955 (h : Rules v units) : v a197 = false → v a275 = false → v a343 = false → v a417 = false → False := h (.noFalse6 2 3 4 5 8 13) (by decide)
theorem s23956 (h : Rules v units) : v a197 = false → v a275 = false → v a343 = false → v a418 = false → False := h (.noFalse6 2 3 4 5 8 14) (by decide)
theorem s23957 (h : Rules v units) : v a197 = false → v a275 = false → v a343 = false → v a419 = false → False := h (.noFalse6 2 3 4 5 8 15) (by decide)
theorem s23966 (h : Rules v units) : v a197 = false → v a275 = false → v a345 = false → v a428 = false → False := h (.noFalse6 2 3 4 5 10 13) (by decide)
theorem s23976 (h : Rules v units) : v a197 = false → v a275 = false → v a348 = false → v a438 = false → False := h (.noFalse6 2 3 4 5 13 14) (by decide)
theorem s23977 (h : Rules v units) : v a197 = false → v a275 = false → v a348 = false → v a439 = false → False := h (.noFalse6 2 3 4 5 13 15) (by decide)
theorem s23978 (h : Rules v units) : v a197 = false → v a275 = false → v a349 = false → v a440 = false → False := h (.noFalse6 2 3 4 5 14 15) (by decide)
theorem s24019 (h : Rules v units) : v a197 = false → v a277 = false → v a360 = false → v a481 = false → False := h (.noFalse6 2 3 4 7 8 13) (by decide)
theorem s24020 (h : Rules v units) : v a197 = false → v a277 = false → v a360 = false → v a482 = false → False := h (.noFalse6 2 3 4 7 8 14) (by decide)
theorem s24021 (h : Rules v units) : v a197 = false → v a277 = false → v a360 = false → v a483 = false → False := h (.noFalse6 2 3 4 7 8 15) (by decide)
theorem s24030 (h : Rules v units) : v a197 = false → v a277 = false → v a362 = false → v a492 = false → False := h (.noFalse6 2 3 4 7 10 13) (by decide)
theorem s24040 (h : Rules v units) : v a197 = false → v a277 = false → v a365 = false → v a502 = false → False := h (.noFalse6 2 3 4 7 13 14) (by decide)
theorem s24041 (h : Rules v units) : v a197 = false → v a277 = false → v a365 = false → v a503 = false → False := h (.noFalse6 2 3 4 7 13 15) (by decide)
theorem s24042 (h : Rules v units) : v a197 = false → v a277 = false → v a366 = false → v a504 = false → False := h (.noFalse6 2 3 4 7 14 15) (by decide)
theorem s24051 (h : Rules v units) : v a197 = false → v a278 = false → v a369 = false → v a513 = false → False := h (.noFalse6 2 3 4 8 10 13) (by decide)
theorem s24054 (h : Rules v units) : v a197 = false → v a278 = false → v a370 = false → v a516 = false → False := h (.noFalse6 2 3 4 8 11 12) (by decide)
theorem s24058 (h : Rules v units) : v a197 = false → v a278 = false → v a371 = false → v a520 = false → False := h (.noFalse6 2 3 4 8 12 13) (by decide)
theorem s24061 (h : Rules v units) : v a197 = false → v a278 = false → v a372 = false → v a523 = false → False := h (.noFalse6 2 3 4 8 13 14) (by decide)
theorem s24062 (h : Rules v units) : v a197 = false → v a278 = false → v a372 = false → v a524 = false → False := h (.noFalse6 2 3 4 8 13 15) (by decide)
theorem s24063 (h : Rules v units) : v a197 = false → v a278 = false → v a373 = false → v a525 = false → False := h (.noFalse6 2 3 4 8 14 15) (by decide)
theorem s24089 (h : Rules v units) : v a197 = false → v a281 = false → v a386 = false → v a551 = false → False := h (.noFalse6 2 3 4 11 12 13) (by decide)
theorem s24098 (h : Rules v units) : v a197 = false → v a283 = false → v a393 = false → v a560 = false → False := h (.noFalse6 2 3 4 13 14 15) (by decide)
theorem s24104 (h : Rules v units) : v a198 = false → v a286 = false → v a396 = false → v a446 = false → False := h (.noFalse6 2 3 5 6 7 13) (by decide)
theorem s24139 (h : Rules v units) : v a198 = false → v a287 = false → v a405 = false → v a481 = false → False := h (.noFalse6 2 3 5 7 8 13) (by decide)
theorem s24150 (h : Rules v units) : v a198 = false → v a287 = false → v a407 = false → v a492 = false → False := h (.noFalse6 2 3 5 7 10 13) (by decide)
theorem s24160 (h : Rules v units) : v a198 = false → v a287 = false → v a410 = false → v a502 = false → False := h (.noFalse6 2 3 5 7 13 14) (by decide)
theorem s24161 (h : Rules v units) : v a198 = false → v a287 = false → v a410 = false → v a503 = false → False := h (.noFalse6 2 3 5 7 13 15) (by decide)
theorem s24171 (h : Rules v units) : v a198 = false → v a288 = false → v a414 = false → v a513 = false → False := h (.noFalse6 2 3 5 8 10 13) (by decide)
theorem s24178 (h : Rules v units) : v a198 = false → v a288 = false → v a416 = false → v a520 = false → False := h (.noFalse6 2 3 5 8 12 13) (by decide)
theorem s24181 (h : Rules v units) : v a198 = false → v a288 = false → v a417 = false → v a523 = false → False := h (.noFalse6 2 3 5 8 13 14) (by decide)
theorem s24186 (h : Rules v units) : v a198 = false → v a289 = false → v a420 = false → v a528 = false → False := h (.noFalse6 2 3 5 9 10 13) (by decide)
theorem s24193 (h : Rules v units) : v a198 = false → v a289 = false → v a422 = false → v a535 = false → False := h (.noFalse6 2 3 5 9 12 13) (by decide)
theorem s24196 (h : Rules v units) : v a198 = false → v a289 = false → v a423 = false → v a538 = false → False := h (.noFalse6 2 3 5 9 13 14) (by decide)
theorem s24270 (h : Rules v units) : v a199 = false → v a298 = false → v a456 = false → v a528 = false → False := h (.noFalse6 2 3 6 9 10 13) (by decide)
theorem s24280 (h : Rules v units) : v a199 = false → v a298 = false → v a459 = false → v a538 = false → False := h (.noFalse6 2 3 6 9 13 14) (by decide)
theorem s24311 (h : Rules v units) : v a200 = false → v a305 = false → v a478 = false → v a513 = false → False := h (.noFalse6 2 3 7 8 10 13) (by decide)
theorem s24321 (h : Rules v units) : v a200 = false → v a305 = false → v a481 = false → v a523 = false → False := h (.noFalse6 2 3 7 8 13 14) (by decide)
theorem s24333 (h : Rules v units) : v a200 = false → v a306 = false → v a486 = false → v a535 = false → False := h (.noFalse6 2 3 7 9 12 13) (by decide)
theorem s24336 (h : Rules v units) : v a200 = false → v a306 = false → v a487 = false → v a538 = false → False := h (.noFalse6 2 3 7 9 13 14) (by decide)
theorem s24393 (h : Rules v units) : v a201 = false → v a317 = false → v a523 = false → v a560 = false → False := h (.noFalse6 2 3 8 13 14 15) (by decide)
theorem s24501 (h : Rules v units) : v a209 = false → v a343 = false → v a414 = false → v a513 = false → False := h (.noFalse6 2 4 5 8 10 13) (by decide)
theorem s24508 (h : Rules v units) : v a209 = false → v a343 = false → v a416 = false → v a520 = false → False := h (.noFalse6 2 4 5 8 12 13) (by decide)
theorem s24511 (h : Rules v units) : v a209 = false → v a343 = false → v a417 = false → v a523 = false → False := h (.noFalse6 2 4 5 8 13 14) (by decide)
theorem s24512 (h : Rules v units) : v a209 = false → v a343 = false → v a417 = false → v a524 = false → False := h (.noFalse6 2 4 5 8 13 15) (by decide)
theorem s24516 (h : Rules v units) : v a209 = false → v a344 = false → v a420 = false → v a528 = false → False := h (.noFalse6 2 4 5 9 10 13) (by decide)
theorem s24523 (h : Rules v units) : v a209 = false → v a344 = false → v a422 = false → v a535 = false → False := h (.noFalse6 2 4 5 9 12 13) (by decide)
theorem s24526 (h : Rules v units) : v a209 = false → v a344 = false → v a423 = false → v a538 = false → False := h (.noFalse6 2 4 5 9 13 14) (by decide)
theorem s24533 (h : Rules v units) : v a209 = false → v a345 = false → v a427 = false → v a545 = false → False := h (.noFalse6 2 4 5 10 12 13) (by decide)
theorem s24539 (h : Rules v units) : v a209 = false → v a346 = false → v a431 = false → v a551 = false → False := h (.noFalse6 2 4 5 11 12 13) (by decide)
theorem s24600 (h : Rules v units) : v a210 = false → v a353 = false → v a456 = false → v a528 = false → False := h (.noFalse6 2 4 6 9 10 13) (by decide)
theorem s24607 (h : Rules v units) : v a210 = false → v a353 = false → v a458 = false → v a535 = false → False := h (.noFalse6 2 4 6 9 12 13) (by decide)
theorem s24610 (h : Rules v units) : v a210 = false → v a353 = false → v a459 = false → v a538 = false → False := h (.noFalse6 2 4 6 9 13 14) (by decide)
theorem s24641 (h : Rules v units) : v a211 = false → v a360 = false → v a478 = false → v a513 = false → False := h (.noFalse6 2 4 7 8 10 13) (by decide)
theorem s24651 (h : Rules v units) : v a211 = false → v a360 = false → v a481 = false → v a523 = false → False := h (.noFalse6 2 4 7 8 13 14) (by decide)
theorem s24652 (h : Rules v units) : v a211 = false → v a360 = false → v a481 = false → v a524 = false → False := h (.noFalse6 2 4 7 8 13 15) (by decide)
theorem s24663 (h : Rules v units) : v a211 = false → v a361 = false → v a486 = false → v a535 = false → False := h (.noFalse6 2 4 7 9 12 13) (by decide)
theorem s24666 (h : Rules v units) : v a211 = false → v a361 = false → v a487 = false → v a538 = false → False := h (.noFalse6 2 4 7 9 13 14) (by decide)
theorem s24708 (h : Rules v units) : v a212 = false → v a369 = false → v a512 = false → v a545 = false → False := h (.noFalse6 2 4 8 10 12 13) (by decide)
theorem s24714 (h : Rules v units) : v a212 = false → v a370 = false → v a516 = false → v a551 = false → False := h (.noFalse6 2 4 8 11 12 13) (by decide)
theorem s24723 (h : Rules v units) : v a212 = false → v a372 = false → v a523 = false → v a560 = false → False := h (.noFalse6 2 4 8 13 14 15) (by decide)
theorem s24734 (h : Rules v units) : v a213 = false → v a376 = false → v a531 = false → v a551 = false → False := h (.noFalse6 2 4 9 11 12 13) (by decide)
theorem s24820 (h : Rules v units) : v a220 = false → v a398 = false → v a459 = false → v a538 = false → False := h (.noFalse6 2 5 6 9 13 14) (by decide)
theorem s24833 (h : Rules v units) : v a220 = false → v a400 = false → v a467 = false → v a551 = false → False := h (.noFalse6 2 5 6 11 12 13) (by decide)
theorem s24851 (h : Rules v units) : v a221 = false → v a405 = false → v a478 = false → v a513 = false → False := h (.noFalse6 2 5 7 8 10 13) (by decide)
theorem s24861 (h : Rules v units) : v a221 = false → v a405 = false → v a481 = false → v a523 = false → False := h (.noFalse6 2 5 7 8 13 14) (by decide)
theorem s24862 (h : Rules v units) : v a221 = false → v a405 = false → v a481 = false → v a524 = false → False := h (.noFalse6 2 5 7 8 13 15) (by decide)
theorem s24873 (h : Rules v units) : v a221 = false → v a406 = false → v a486 = false → v a535 = false → False := h (.noFalse6 2 5 7 9 12 13) (by decide)
theorem s24876 (h : Rules v units) : v a221 = false → v a406 = false → v a487 = false → v a538 = false → False := h (.noFalse6 2 5 7 9 13 14) (by decide)
theorem s24924 (h : Rules v units) : v a222 = false → v a415 = false → v a516 = false → v a551 = false → False := h (.noFalse6 2 5 8 11 12 13) (by decide)
theorem s24933 (h : Rules v units) : v a222 = false → v a417 = false → v a523 = false → v a560 = false → False := h (.noFalse6 2 5 8 13 14 15) (by decide)
theorem s24944 (h : Rules v units) : v a223 = false → v a421 = false → v a531 = false → v a551 = false → False := h (.noFalse6 2 5 9 11 12 13) (by decide)
theorem s25114 (h : Rules v units) : v a239 = false → v a478 = false → v a512 = false → v a545 = false → False := h (.noFalse6 2 7 8 10 12 13) (by decide)
theorem s25117 (h : Rules v units) : v a239 = false → v a478 = false → v a513 = false → v a548 = false → False := h (.noFalse6 2 7 8 10 13 14) (by decide)
theorem s25118 (h : Rules v units) : v a239 = false → v a478 = false → v a513 = false → v a549 = false → False := h (.noFalse6 2 7 8 10 13 15) (by decide)
theorem s25129 (h : Rules v units) : v a239 = false → v a481 = false → v a523 = false → v a560 = false → False := h (.noFalse6 2 7 8 13 14 15) (by decide)
theorem s25134 (h : Rules v units) : v a240 = false → v a484 = false → v a527 = false → v a545 = false → False := h (.noFalse6 2 7 9 10 12 13) (by decide)
theorem s25158 (h : Rules v units) : v a241 = false → v a491 = false → v a546 = false → v a559 = false → False := h (.noFalse6 2 7 10 12 14 15) (by decide)
theorem s25175 (h : Rules v units) : v a247 = false → v a506 = false → v a531 = false → v a551 = false → False := h (.noFalse6 2 8 9 11 12 13) (by decide)
theorem s25185 (h : Rules v units) : v a248 = false → v a511 = false → v a541 = false → v a551 = false → False := h (.noFalse6 2 8 10 11 12 13) (by decide)
theorem s25967 (h : Rules v units) : v a313 = false → v a506 = false → v a531 = false → v a551 = false → False := h (.noFalse6 3 8 9 11 12 13) (by decide)
theorem s25977 (h : Rules v units) : v a314 = false → v a511 = false → v a541 = false → v a551 = false → False := h (.noFalse6 3 8 10 11 12 13) (by decide)
theorem s26071 (h : Rules v units) : v a341 = false → v a398 = false → v a458 = false → v a535 = false → False := h (.noFalse6 4 5 6 9 12 13) (by decide)
theorem s26087 (h : Rules v units) : v a341 = false → v a400 = false → v a467 = false → v a551 = false → False := h (.noFalse6 4 5 6 11 12 13) (by decide)
theorem s26105 (h : Rules v units) : v a342 = false → v a405 = false → v a478 = false → v a513 = false → False := h (.noFalse6 4 5 7 8 10 13) (by decide)
theorem s26115 (h : Rules v units) : v a342 = false → v a405 = false → v a481 = false → v a523 = false → False := h (.noFalse6 4 5 7 8 13 14) (by decide)
theorem s26116 (h : Rules v units) : v a342 = false → v a405 = false → v a481 = false → v a524 = false → False := h (.noFalse6 4 5 7 8 13 15) (by decide)
theorem s26127 (h : Rules v units) : v a342 = false → v a406 = false → v a486 = false → v a535 = false → False := h (.noFalse6 4 5 7 9 12 13) (by decide)
theorem s26130 (h : Rules v units) : v a342 = false → v a406 = false → v a487 = false → v a538 = false → False := h (.noFalse6 4 5 7 9 13 14) (by decide)
theorem s26172 (h : Rules v units) : v a343 = false → v a414 = false → v a512 = false → v a545 = false → False := h (.noFalse6 4 5 8 10 12 13) (by decide)
theorem s26178 (h : Rules v units) : v a343 = false → v a415 = false → v a516 = false → v a551 = false → False := h (.noFalse6 4 5 8 11 12 13) (by decide)
theorem s26187 (h : Rules v units) : v a343 = false → v a417 = false → v a523 = false → v a560 = false → False := h (.noFalse6 4 5 8 13 14 15) (by decide)
theorem s26198 (h : Rules v units) : v a344 = false → v a421 = false → v a531 = false → v a551 = false → False := h (.noFalse6 4 5 9 11 12 13) (by decide)
theorem s26298 (h : Rules v units) : v a352 = false → v a450 = false → v a512 = false → v a545 = false → False := h (.noFalse6 4 6 8 10 12 13) (by decide)
theorem s26318 (h : Rules v units) : v a353 = false → v a456 = false → v a527 = false → v a545 = false → False := h (.noFalse6 4 6 9 10 12 13) (by decide)
theorem s26368 (h : Rules v units) : v a360 = false → v a478 = false → v a512 = false → v a545 = false → False := h (.noFalse6 4 7 8 10 12 13) (by decide)
theorem s26371 (h : Rules v units) : v a360 = false → v a478 = false → v a513 = false → v a548 = false → False := h (.noFalse6 4 7 8 10 13 14) (by decide)
theorem s26372 (h : Rules v units) : v a360 = false → v a478 = false → v a513 = false → v a549 = false → False := h (.noFalse6 4 7 8 10 13 15) (by decide)
theorem s26383 (h : Rules v units) : v a360 = false → v a481 = false → v a523 = false → v a560 = false → False := h (.noFalse6 4 7 8 13 14 15) (by decide)
theorem s26388 (h : Rules v units) : v a361 = false → v a484 = false → v a527 = false → v a545 = false → False := h (.noFalse6 4 7 9 10 12 13) (by decide)
theorem s26412 (h : Rules v units) : v a362 = false → v a491 = false → v a546 = false → v a559 = false → False := h (.noFalse6 4 7 10 12 14 15) (by decide)
theorem s26413 (h : Rules v units) : v a362 = false → v a492 = false → v a548 = false → v a560 = false → False := h (.noFalse6 4 7 10 13 14 15) (by decide)
theorem s26429 (h : Rules v units) : v a368 = false → v a506 = false → v a531 = false → v a551 = false → False := h (.noFalse6 4 8 9 11 12 13) (by decide)
theorem s26439 (h : Rules v units) : v a369 = false → v a511 = false → v a541 = false → v a551 = false → False := h (.noFalse6 4 8 10 11 12 13) (by decide)
theorem s26620 (h : Rules v units) : v a405 = false → v a478 = false → v a512 = false → v a545 = false → False := h (.noFalse6 5 7 8 10 12 13) (by decide)
theorem s26623 (h : Rules v units) : v a405 = false → v a478 = false → v a513 = false → v a548 = false → False := h (.noFalse6 5 7 8 10 13 14) (by decide)
theorem s26624 (h : Rules v units) : v a405 = false → v a478 = false → v a513 = false → v a549 = false → False := h (.noFalse6 5 7 8 10 13 15) (by decide)
theorem s26635 (h : Rules v units) : v a405 = false → v a481 = false → v a523 = false → v a560 = false → False := h (.noFalse6 5 7 8 13 14 15) (by decide)
theorem s26640 (h : Rules v units) : v a406 = false → v a484 = false → v a527 = false → v a545 = false → False := h (.noFalse6 5 7 9 10 12 13) (by decide)
theorem s26665 (h : Rules v units) : v a407 = false → v a492 = false → v a548 = false → v a560 = false → False := h (.noFalse6 5 7 10 13 14 15) (by decide)
theorem s26681 (h : Rules v units) : v a413 = false → v a506 = false → v a531 = false → v a551 = false → False := h (.noFalse6 5 8 9 11 12 13) (by decide)
theorem s26691 (h : Rules v units) : v a414 = false → v a511 = false → v a541 = false → v a551 = false → False := h (.noFalse6 5 8 10 11 12 13) (by decide)
theorem s26882 (h : Rules v units) : v a478 = false → v a513 = false → v a548 = false → v a560 = false → False := h (.noFalse6 7 8 10 13 14 15) (by decide)
theorem s26909 (h : Rules v units) : v a505 = false → v a526 = false → v a541 = false → v a551 = false → False := h (.noFalse6 8 9 10 11 12 13) (by decide)
theorem s26918 (h : Rules v units) : v a505 = false → v a528 = false → v a548 = false → v a560 = false → False := h (.noFalse6 8 9 10 13 14 15) (by decide)
theorem s26919 (h : Rules v units) : v a506 = false → v a531 = false → v a551 = false → v a557 = false → False := h (.noFalse6 8 9 11 12 13 14) (by decide)
theorem s26921 (h : Rules v units) : v a506 = false → v a531 = false → v a552 = false → v a559 = false → False := h (.noFalse6 8 9 11 12 14 15) (by decide)
theorem s26922 (h : Rules v units) : v a506 = false → v a532 = false → v a554 = false → v a560 = false → False := h (.noFalse6 8 9 11 13 14 15) (by decide)
theorem s26960 (h : Rules v units) : v a805 = true → v a685 = true → False := h (.joined44 0 5) (by decide)
theorem s26961 (h : Rules v units) : v a565 = true → v a925 = true → False := h (.joined35 0 5) (by decide)
theorem s26962 (h : Rules v units) : v a4 = true → v a565 = false → False := h (.end3True 0 1 5) (by decide)
theorem s26963 (h : Rules v units) : v a17 = true → v a565 = false → False := h (.end3True 0 2 5) (by decide)
theorem s26965 (h : Rules v units) : v a40 = true → v a565 = false → False := h (.end3True 0 4 5) (by decide)
theorem s26966 (h : Rules v units) : v a1 = true → v a108 = true → v a805 = false → False := h (.end4True 0 1 2 5) (by decide)
theorem s26969 (h : Rules v units) : v a2 = false → v a120 = false → v a685 = false → False := h (.end4False 0 1 3 5) (by decide)
theorem s26970 (h : Rules v units) : v a3 = true → v a131 = true → v a805 = false → False := h (.end4True 0 1 4 5) (by decide)
theorem s26973 (h : Rules v units) : v a15 = false → v a198 = false → v a685 = false → False := h (.end4False 0 2 3 5) (by decide)
theorem s26974 (h : Rules v units) : v a16 = true → v a209 = true → v a805 = false → False := h (.end4True 0 2 4 5) (by decide)
theorem s26977 (h : Rules v units) : v a28 = false → v a275 = false → v a685 = false → False := h (.end4False 0 3 4 5) (by decide)
theorem s26978 (h : Rules v units) : v a1 = false → v a106 = false → v a198 = false → v a925 = false → False := h (.end5False 0 1 2 3 5) (by decide)
theorem s26980 (h : Rules v units) : v a2 = false → v a119 = false → v a275 = false → v a925 = false → False := h (.end5False 0 1 3 4 5) (by decide)
theorem s26981 (h : Rules v units) : v a15 = false → v a197 = false → v a275 = false → v a925 = false → False := h (.end5False 0 2 3 4 5) (by decide)
theorem s26982 (h : Rules v units) : v a806 = true → v a686 = true → False := h (.joined44 0 6) (by decide)
theorem s26989 (h : Rules v units) : v a1 = true → v a109 = true → v a806 = false → False := h (.end4True 0 1 2 6) (by decide)
theorem s26990 (h : Rules v units) : v a1 = false → v a109 = false → v a686 = false → False := h (.end4False 0 1 2 6) (by decide)
theorem s26992 (h : Rules v units) : v a2 = false → v a121 = false → v a686 = false → False := h (.end4False 0 1 3 6) (by decide)
theorem s26993 (h : Rules v units) : v a3 = true → v a132 = true → v a806 = false → False := h (.end4True 0 1 4 6) (by decide)
theorem s26998 (h : Rules v units) : v a15 = false → v a199 = false → v a686 = false → False := h (.end4False 0 2 3 6) (by decide)
theorem s26999 (h : Rules v units) : v a16 = true → v a210 = true → v a806 = false → False := h (.end4True 0 2 4 6) (by decide)
theorem s27001 (h : Rules v units) : v a17 = true → v a220 = true → v a806 = false → False := h (.end4True 0 2 5 6) (by decide)
theorem s27004 (h : Rules v units) : v a28 = false → v a276 = false → v a686 = false → False := h (.end4False 0 3 4 6) (by decide)
theorem s27006 (h : Rules v units) : v a29 = false → v a286 = false → v a686 = false → False := h (.end4False 0 3 5 6) (by decide)
theorem s27007 (h : Rules v units) : v a40 = true → v a341 = true → v a806 = false → False := h (.end4True 0 4 5 6) (by decide)
theorem s27019 (h : Rules v units) : v a807 = true → v a687 = true → False := h (.joined44 0 7) (by decide)
theorem s27020 (h : Rules v units) : v a567 = true → v a927 = true → False := h (.joined35 0 7) (by decide)
theorem s27021 (h : Rules v units) : v a6 = true → v a567 = false → False := h (.end3True 0 1 7) (by decide)
theorem s27022 (h : Rules v units) : v a19 = true → v a567 = false → False := h (.end3True 0 2 7) (by decide)
theorem s27024 (h : Rules v units) : v a42 = true → v a567 = false → False := h (.end3True 0 4 7) (by decide)
theorem s27025 (h : Rules v units) : v a52 = true → v a567 = false → False := h (.end3True 0 5 7) (by decide)
theorem s27027 (h : Rules v units) : v a1 = true → v a110 = true → v a807 = false → False := h (.end4True 0 1 2 7) (by decide)
theorem s27028 (h : Rules v units) : v a1 = false → v a110 = false → v a687 = false → False := h (.end4False 0 1 2 7) (by decide)
theorem s27029 (h : Rules v units) : v a2 = true → v a122 = true → v a807 = false → False := h (.end4True 0 1 3 7) (by decide)
theorem s27030 (h : Rules v units) : v a2 = false → v a122 = false → v a687 = false → False := h (.end4False 0 1 3 7) (by decide)
theorem s27031 (h : Rules v units) : v a3 = true → v a133 = true → v a807 = false → False := h (.end4True 0 1 4 7) (by decide)
theorem s27033 (h : Rules v units) : v a4 = true → v a143 = true → v a807 = false → False := h (.end4True 0 1 5 7) (by decide)
theorem s27034 (h : Rules v units) : v a4 = false → v a143 = false → v a687 = false → False := h (.end4False 0 1 5 7) (by decide)
theorem s27037 (h : Rules v units) : v a15 = true → v a200 = true → v a807 = false → False := h (.end4True 0 2 3 7) (by decide)
theorem s27038 (h : Rules v units) : v a15 = false → v a200 = false → v a687 = false → False := h (.end4False 0 2 3 7) (by decide)
theorem s27039 (h : Rules v units) : v a16 = true → v a211 = true → v a807 = false → False := h (.end4True 0 2 4 7) (by decide)
theorem s27041 (h : Rules v units) : v a17 = true → v a221 = true → v a807 = false → False := h (.end4True 0 2 5 7) (by decide)
theorem s27045 (h : Rules v units) : v a28 = true → v a277 = true → v a807 = false → False := h (.end4True 0 3 4 7) (by decide)
theorem s27046 (h : Rules v units) : v a28 = false → v a277 = false → v a687 = false → False := h (.end4False 0 3 4 7) (by decide)
theorem s27047 (h : Rules v units) : v a29 = true → v a287 = true → v a807 = false → False := h (.end4True 0 3 5 7) (by decide)
theorem s27048 (h : Rules v units) : v a29 = false → v a287 = false → v a687 = false → False := h (.end4False 0 3 5 7) (by decide)
theorem s27050 (h : Rules v units) : v a30 = false → v a296 = false → v a687 = false → False := h (.end4False 0 3 6 7) (by decide)
theorem s27051 (h : Rules v units) : v a40 = true → v a342 = true → v a807 = false → False := h (.end4True 0 4 5 7) (by decide)
theorem s27052 (h : Rules v units) : v a40 = false → v a342 = false → v a687 = false → False := h (.end4False 0 4 5 7) (by decide)
theorem s27054 (h : Rules v units) : v a41 = false → v a351 = false → v a687 = false → False := h (.end4False 0 4 6 7) (by decide)
theorem s27056 (h : Rules v units) : v a51 = false → v a396 = false → v a687 = false → False := h (.end4False 0 5 6 7) (by decide)
theorem s27057 (h : Rules v units) : v a1 = false → v a106 = false → v a200 = false → v a927 = false → False := h (.end5False 0 1 2 3 7) (by decide)
theorem s27058 (h : Rules v units) : v a1 = false → v a107 = false → v a211 = false → v a927 = false → False := h (.end5False 0 1 2 4 7) (by decide)
theorem s27059 (h : Rules v units) : v a1 = false → v a108 = false → v a221 = false → v a927 = false → False := h (.end5False 0 1 2 5 7) (by decide)
theorem s27060 (h : Rules v units) : v a1 = false → v a109 = false → v a230 = false → v a927 = false → False := h (.end5False 0 1 2 6 7) (by decide)
theorem s27061 (h : Rules v units) : v a2 = false → v a119 = false → v a277 = false → v a927 = false → False := h (.end5False 0 1 3 4 7) (by decide)
theorem s27062 (h : Rules v units) : v a2 = false → v a120 = false → v a287 = false → v a927 = false → False := h (.end5False 0 1 3 5 7) (by decide)
theorem s27063 (h : Rules v units) : v a2 = false → v a121 = false → v a296 = false → v a927 = false → False := h (.end5False 0 1 3 6 7) (by decide)
theorem s27067 (h : Rules v units) : v a15 = false → v a197 = false → v a277 = false → v a927 = false → False := h (.end5False 0 2 3 4 7) (by decide)
theorem s27069 (h : Rules v units) : v a15 = false → v a199 = false → v a296 = false → v a927 = false → False := h (.end5False 0 2 3 6 7) (by decide)
theorem s27070 (h : Rules v units) : v a16 = false → v a209 = false → v a342 = false → v a927 = false → False := h (.end5False 0 2 4 5 7) (by decide)
theorem s27073 (h : Rules v units) : v a28 = false → v a275 = false → v a342 = false → v a927 = false → False := h (.end5False 0 3 4 5 7) (by decide)
theorem s27074 (h : Rules v units) : v a28 = false → v a276 = false → v a351 = false → v a927 = false → False := h (.end5False 0 3 4 6 7) (by decide)
theorem s27075 (h : Rules v units) : v a29 = false → v a286 = false → v a396 = false → v a927 = false → False := h (.end5False 0 3 5 6 7) (by decide)
theorem s27078 (h : Rules v units) : v a568 = true → v a928 = true → False := h (.joined35 0 8) (by decide)
theorem s27079 (h : Rules v units) : v a7 = true → v a568 = false → False := h (.end3True 0 1 8) (by decide)
theorem s27080 (h : Rules v units) : v a20 = true → v a568 = false → False := h (.end3True 0 2 8) (by decide)
theorem s27082 (h : Rules v units) : v a43 = true → v a568 = false → False := h (.end3True 0 4 8) (by decide)
theorem s27083 (h : Rules v units) : v a53 = true → v a568 = false → False := h (.end3True 0 5 8) (by decide)
theorem s27085 (h : Rules v units) : v a70 = true → v a568 = false → False := h (.end3True 0 7 8) (by decide)
theorem s27128 (h : Rules v units) : v a1 = false → v a106 = false → v a201 = false → v a928 = false → False := h (.end5False 0 1 2 3 8) (by decide)
theorem s27129 (h : Rules v units) : v a1 = false → v a107 = false → v a212 = false → v a928 = false → False := h (.end5False 0 1 2 4 8) (by decide)
theorem s27130 (h : Rules v units) : v a1 = false → v a108 = false → v a222 = false → v a928 = false → False := h (.end5False 0 1 2 5 8) (by decide)
theorem s27133 (h : Rules v units) : v a2 = false → v a119 = false → v a278 = false → v a928 = false → False := h (.end5False 0 1 3 4 8) (by decide)
theorem s27134 (h : Rules v units) : v a2 = false → v a120 = false → v a288 = false → v a928 = false → False := h (.end5False 0 1 3 5 8) (by decide)
theorem s27135 (h : Rules v units) : v a2 = false → v a121 = false → v a297 = false → v a928 = false → False := h (.end5False 0 1 3 6 8) (by decide)
theorem s27136 (h : Rules v units) : v a2 = false → v a122 = false → v a305 = false → v a928 = false → False := h (.end5False 0 1 3 7 8) (by decide)
theorem s27143 (h : Rules v units) : v a15 = false → v a197 = false → v a278 = false → v a928 = false → False := h (.end5False 0 2 3 4 8) (by decide)
theorem s27147 (h : Rules v units) : v a16 = false → v a209 = false → v a343 = false → v a928 = false → False := h (.end5False 0 2 4 5 8) (by decide)
theorem s27154 (h : Rules v units) : v a28 = false → v a276 = false → v a352 = false → v a928 = false → False := h (.end5False 0 3 4 6 8) (by decide)
theorem s27155 (h : Rules v units) : v a28 = false → v a277 = false → v a360 = false → v a928 = false → False := h (.end5False 0 3 4 7 8) (by decide)
theorem s27163 (h : Rules v units) : v a809 = true → v a689 = true → False := h (.joined44 0 9) (by decide)
theorem s27164 (h : Rules v units) : v a569 = true → v a929 = true → False := h (.joined35 0 9) (by decide)
theorem s27172 (h : Rules v units) : v a78 = true → v a569 = false → False := h (.end3True 0 8 9) (by decide)
theorem s27174 (h : Rules v units) : v a1 = false → v a112 = false → v a689 = false → False := h (.end4False 0 1 2 9) (by decide)
theorem s27176 (h : Rules v units) : v a2 = false → v a124 = false → v a689 = false → False := h (.end4False 0 1 3 9) (by decide)
theorem s27185 (h : Rules v units) : v a7 = true → v a169 = true → v a809 = false → False := h (.end4True 0 1 8 9) (by decide)
end W386H1FT
