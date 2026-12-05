import EndpointBase
namespace W386H1TT
open W386Endpoint W40Rules W40Coloring W40Atoms
abbrev a1 : Atom := color 0 1 2
abbrev a2 : Atom := color 0 1 3
abbrev a3 : Atom := color 0 1 4
abbrev a5 : Atom := color 0 1 6
abbrev a6 : Atom := color 0 1 7
abbrev a7 : Atom := color 0 1 8
abbrev a8 : Atom := color 0 1 9
abbrev a15 : Atom := color 0 2 3
abbrev a17 : Atom := color 0 2 5
abbrev a19 : Atom := color 0 2 7
abbrev a20 : Atom := color 0 2 8
abbrev a28 : Atom := color 0 3 4
abbrev a29 : Atom := color 0 3 5
abbrev a35 : Atom := color 0 3 11
abbrev a41 : Atom := color 0 4 6
abbrev a42 : Atom := color 0 4 7
abbrev a56 : Atom := color 0 5 11
abbrev a70 : Atom := color 0 7 8
abbrev a78 : Atom := color 0 8 9
abbrev a79 : Atom := color 0 8 10
abbrev a91 : Atom := color 0 10 11
abbrev a106 : Atom := color 1 2 3
abbrev a107 : Atom := color 1 2 4
abbrev a108 : Atom := color 1 2 5
abbrev a109 : Atom := color 1 2 6
abbrev a110 : Atom := color 1 2 7
abbrev a111 : Atom := color 1 2 8
abbrev a113 : Atom := color 1 2 10
abbrev a119 : Atom := color 1 3 4
abbrev a120 : Atom := color 1 3 5
abbrev a121 : Atom := color 1 3 6
abbrev a131 : Atom := color 1 4 5
abbrev a132 : Atom := color 1 4 6
abbrev a154 : Atom := color 1 6 9
abbrev a161 : Atom := color 1 7 8
abbrev a162 : Atom := color 1 7 9
abbrev a169 : Atom := color 1 8 9
abbrev a170 : Atom := color 1 8 10
abbrev a171 : Atom := color 1 8 11
abbrev a173 : Atom := color 1 8 13
abbrev a177 : Atom := color 1 9 11
abbrev a197 : Atom := color 2 3 4
abbrev a198 : Atom := color 2 3 5
abbrev a199 : Atom := color 2 3 6
abbrev a200 : Atom := color 2 3 7
abbrev a202 : Atom := color 2 3 9
abbrev a203 : Atom := color 2 3 10
abbrev a204 : Atom := color 2 3 11
abbrev a205 : Atom := color 2 3 12
abbrev a209 : Atom := color 2 4 5
abbrev a210 : Atom := color 2 4 6
abbrev a211 : Atom := color 2 4 7
abbrev a213 : Atom := color 2 4 9
abbrev a214 : Atom := color 2 4 10
abbrev a215 : Atom := color 2 4 11
abbrev a216 : Atom := color 2 4 12
abbrev a220 : Atom := color 2 5 6
abbrev a221 : Atom := color 2 5 7
abbrev a222 : Atom := color 2 5 8
abbrev a223 : Atom := color 2 5 9
abbrev a224 : Atom := color 2 5 10
abbrev a225 : Atom := color 2 5 11
abbrev a226 : Atom := color 2 5 12
abbrev a231 : Atom := color 2 6 8
abbrev a232 : Atom := color 2 6 9
abbrev a233 : Atom := color 2 6 10
abbrev a234 : Atom := color 2 6 11
abbrev a239 : Atom := color 2 7 8
abbrev a240 : Atom := color 2 7 9
abbrev a241 : Atom := color 2 7 10
abbrev a244 : Atom := color 2 7 13
abbrev a245 : Atom := color 2 7 14
abbrev a247 : Atom := color 2 8 9
abbrev a248 : Atom := color 2 8 10
abbrev a249 : Atom := color 2 8 11
abbrev a251 : Atom := color 2 8 13
abbrev a260 : Atom := color 2 10 11
abbrev a261 : Atom := color 2 10 12
abbrev a275 : Atom := color 3 4 5
abbrev a276 : Atom := color 3 4 6
abbrev a277 : Atom := color 3 4 7
abbrev a278 : Atom := color 3 4 8
abbrev a279 : Atom := color 3 4 9
abbrev a280 : Atom := color 3 4 10
abbrev a281 : Atom := color 3 4 11
abbrev a282 : Atom := color 3 4 12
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
abbrev a305 : Atom := color 3 7 8
abbrev a320 : Atom := color 3 9 10
abbrev a326 : Atom := color 3 10 11
abbrev a327 : Atom := color 3 10 12
abbrev a331 : Atom := color 3 11 12
abbrev a335 : Atom := color 3 12 13
abbrev a341 : Atom := color 4 5 6
abbrev a342 : Atom := color 4 5 7
abbrev a344 : Atom := color 4 5 9
abbrev a345 : Atom := color 4 5 10
abbrev a346 : Atom := color 4 5 11
abbrev a347 : Atom := color 4 5 12
abbrev a351 : Atom := color 4 6 7
abbrev a352 : Atom := color 4 6 8
abbrev a353 : Atom := color 4 6 9
abbrev a354 : Atom := color 4 6 10
abbrev a355 : Atom := color 4 6 11
abbrev a357 : Atom := color 4 6 13
abbrev a360 : Atom := color 4 7 8
abbrev a361 : Atom := color 4 7 9
abbrev a365 : Atom := color 4 7 13
abbrev a366 : Atom := color 4 7 14
abbrev a368 : Atom := color 4 8 9
abbrev a369 : Atom := color 4 8 10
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
abbrev a396 : Atom := color 5 6 7
abbrev a397 : Atom := color 5 6 8
abbrev a398 : Atom := color 5 6 9
abbrev a399 : Atom := color 5 6 10
abbrev a400 : Atom := color 5 6 11
abbrev a405 : Atom := color 5 7 8
abbrev a406 : Atom := color 5 7 9
abbrev a410 : Atom := color 5 7 13
abbrev a411 : Atom := color 5 7 14
abbrev a412 : Atom := color 5 7 15
abbrev a413 : Atom := color 5 8 9
abbrev a417 : Atom := color 5 8 13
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
abbrev a441 : Atom := color 6 7 8
abbrev a442 : Atom := color 6 7 9
abbrev a446 : Atom := color 6 7 13
abbrev a447 : Atom := color 6 7 14
abbrev a448 : Atom := color 6 7 15
abbrev a449 : Atom := color 6 8 9
abbrev a450 : Atom := color 6 8 10
abbrev a453 : Atom := color 6 8 13
abbrev a456 : Atom := color 6 9 10
abbrev a457 : Atom := color 6 9 11
abbrev a458 : Atom := color 6 9 12
abbrev a459 : Atom := color 6 9 13
abbrev a462 : Atom := color 6 10 11
abbrev a463 : Atom := color 6 10 12
abbrev a464 : Atom := color 6 10 13
abbrev a465 : Atom := color 6 10 14
abbrev a467 : Atom := color 6 11 12
abbrev a468 : Atom := color 6 11 13
abbrev a475 : Atom := color 6 13 15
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
abbrev a491 : Atom := color 7 10 12
abbrev a492 : Atom := color 7 10 13
abbrev a502 : Atom := color 7 13 14
abbrev a503 : Atom := color 7 13 15
abbrev a504 : Atom := color 7 14 15
abbrev a505 : Atom := color 8 9 10
abbrev a506 : Atom := color 8 9 11
abbrev a507 : Atom := color 8 9 12
abbrev a511 : Atom := color 8 10 11
abbrev a512 : Atom := color 8 10 12
abbrev a513 : Atom := color 8 10 13
abbrev a514 : Atom := color 8 10 14
abbrev a516 : Atom := color 8 11 12
abbrev a520 : Atom := color 8 12 13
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
abbrev a548 : Atom := color 10 13 14
abbrev a549 : Atom := color 10 13 15
abbrev a550 : Atom := color 10 14 15
abbrev a551 : Atom := color 11 12 13
abbrev a552 : Atom := color 11 12 14
abbrev a553 : Atom := color 11 12 15
abbrev a554 : Atom := color 11 13 14
abbrev a557 : Atom := color 12 13 14
abbrev a559 : Atom := color 12 14 15
abbrev a560 : Atom := color 13 14 15
abbrev a567 : Atom := auxiliary 1 0 7
abbrev a568 : Atom := auxiliary 1 0 8
abbrev a569 : Atom := auxiliary 1 0 9
abbrev a570 : Atom := auxiliary 1 0 10
abbrev a581 : Atom := auxiliary 1 1 7
abbrev a583 : Atom := auxiliary 1 1 9
abbrev a584 : Atom := auxiliary 1 1 10
abbrev a585 : Atom := auxiliary 1 1 11
abbrev a587 : Atom := auxiliary 1 1 13
abbrev a594 : Atom := auxiliary 1 2 7
abbrev a596 : Atom := auxiliary 1 2 9
abbrev a597 : Atom := auxiliary 1 2 10
abbrev a598 : Atom := auxiliary 1 2 11
abbrev a600 : Atom := auxiliary 1 2 13
abbrev a601 : Atom := auxiliary 1 2 14
abbrev a623 : Atom := auxiliary 1 4 13
abbrev a624 : Atom := auxiliary 1 4 14
abbrev a633 : Atom := auxiliary 1 5 13
abbrev a634 : Atom := auxiliary 1 5 14
abbrev a635 : Atom := auxiliary 1 5 15
abbrev a642 : Atom := auxiliary 1 6 13
abbrev a643 : Atom := auxiliary 1 6 14
abbrev a644 : Atom := auxiliary 1 6 15
abbrev a652 : Atom := auxiliary 1 7 15
abbrev a657 : Atom := auxiliary 1 8 13
abbrev a658 : Atom := auxiliary 1 8 14
abbrev a659 : Atom := auxiliary 1 8 15
abbrev a686 : Atom := auxiliary 2 0 6
abbrev a687 : Atom := auxiliary 2 0 7
abbrev a689 : Atom := auxiliary 2 0 9
abbrev a700 : Atom := auxiliary 2 1 6
abbrev a701 : Atom := auxiliary 2 1 7
abbrev a703 : Atom := auxiliary 2 1 9
abbrev a705 : Atom := auxiliary 2 1 11
abbrev a706 : Atom := auxiliary 2 1 12
abbrev a713 : Atom := auxiliary 2 2 6
abbrev a716 : Atom := auxiliary 2 2 9
abbrev a717 : Atom := auxiliary 2 2 10
abbrev a718 : Atom := auxiliary 2 2 11
abbrev a719 : Atom := auxiliary 2 2 12
abbrev a720 : Atom := auxiliary 2 2 13
abbrev a730 : Atom := auxiliary 2 3 11
abbrev a732 : Atom := auxiliary 2 3 13
abbrev a740 : Atom := auxiliary 2 4 10
abbrev a741 : Atom := auxiliary 2 4 11
abbrev a742 : Atom := auxiliary 2 4 12
abbrev a743 : Atom := auxiliary 2 4 13
abbrev a744 : Atom := auxiliary 2 4 14
abbrev a750 : Atom := auxiliary 2 5 10
abbrev a751 : Atom := auxiliary 2 5 11
abbrev a753 : Atom := auxiliary 2 5 13
abbrev a762 : Atom := auxiliary 2 6 13
abbrev a763 : Atom := auxiliary 2 6 14
abbrev a764 : Atom := auxiliary 2 6 15
abbrev a776 : Atom := auxiliary 2 8 12
abbrev a778 : Atom := auxiliary 2 8 14
abbrev a779 : Atom := auxiliary 2 8 15
abbrev a784 : Atom := auxiliary 2 9 14
abbrev a785 : Atom := auxiliary 2 9 15
abbrev a806 : Atom := auxiliary 3 0 6
abbrev a807 : Atom := auxiliary 3 0 7
abbrev a809 : Atom := auxiliary 3 0 9
abbrev a820 : Atom := auxiliary 3 1 6
abbrev a821 : Atom := auxiliary 3 1 7
abbrev a823 : Atom := auxiliary 3 1 9
abbrev a825 : Atom := auxiliary 3 1 11
abbrev a826 : Atom := auxiliary 3 1 12
abbrev a833 : Atom := auxiliary 3 2 6
abbrev a836 : Atom := auxiliary 3 2 9
abbrev a837 : Atom := auxiliary 3 2 10
abbrev a838 : Atom := auxiliary 3 2 11
abbrev a839 : Atom := auxiliary 3 2 12
abbrev a840 : Atom := auxiliary 3 2 13
abbrev a850 : Atom := auxiliary 3 3 11
abbrev a852 : Atom := auxiliary 3 3 13
abbrev a860 : Atom := auxiliary 3 4 10
abbrev a861 : Atom := auxiliary 3 4 11
abbrev a862 : Atom := auxiliary 3 4 12
abbrev a863 : Atom := auxiliary 3 4 13
abbrev a864 : Atom := auxiliary 3 4 14
abbrev a870 : Atom := auxiliary 3 5 10
abbrev a871 : Atom := auxiliary 3 5 11
abbrev a873 : Atom := auxiliary 3 5 13
abbrev a882 : Atom := auxiliary 3 6 13
abbrev a883 : Atom := auxiliary 3 6 14
abbrev a884 : Atom := auxiliary 3 6 15
abbrev a896 : Atom := auxiliary 3 8 12
abbrev a898 : Atom := auxiliary 3 8 14
abbrev a899 : Atom := auxiliary 3 8 15
abbrev a904 : Atom := auxiliary 3 9 14
abbrev a905 : Atom := auxiliary 3 9 15
abbrev a927 : Atom := auxiliary 4 0 7
abbrev a928 : Atom := auxiliary 4 0 8
abbrev a929 : Atom := auxiliary 4 0 9
abbrev a930 : Atom := auxiliary 4 0 10
abbrev a941 : Atom := auxiliary 4 1 7
abbrev a943 : Atom := auxiliary 4 1 9
abbrev a944 : Atom := auxiliary 4 1 10
abbrev a945 : Atom := auxiliary 4 1 11
abbrev a947 : Atom := auxiliary 4 1 13
abbrev a954 : Atom := auxiliary 4 2 7
abbrev a956 : Atom := auxiliary 4 2 9
abbrev a957 : Atom := auxiliary 4 2 10
abbrev a958 : Atom := auxiliary 4 2 11
abbrev a960 : Atom := auxiliary 4 2 13
abbrev a961 : Atom := auxiliary 4 2 14
abbrev a983 : Atom := auxiliary 4 4 13
abbrev a984 : Atom := auxiliary 4 4 14
abbrev a993 : Atom := auxiliary 4 5 13
abbrev a994 : Atom := auxiliary 4 5 14
abbrev a995 : Atom := auxiliary 4 5 15
abbrev a1002 : Atom := auxiliary 4 6 13
abbrev a1003 : Atom := auxiliary 4 6 14
abbrev a1004 : Atom := auxiliary 4 6 15
abbrev a1012 : Atom := auxiliary 4 7 15
abbrev a1017 : Atom := auxiliary 4 8 13
abbrev a1018 : Atom := auxiliary 4 8 14
abbrev a1019 : Atom := auxiliary 4 8 15
def units : List W40Rules.Unit := [((6,7,8),true),((7,8,9),true),((2,3,4),false),((11,12,13),false),((4,6,8),true),((7,9,11),true)]
variable {v : Atom → Bool}
theorem s209 (h : Rules v units) : v a3 = false → v a5 = true → v a41 = false → False := h (.packet 0 1 4 6 0 false) (by decide)
theorem s443 (h : Rules v units) : v a6 = false → v a7 = true → v a161 = false → False := h (.packet 0 1 7 8 1 false) (by decide)
theorem s451 (h : Rules v units) : v a6 = false → v a8 = true → v a162 = false → False := h (.packet 0 1 7 9 1 false) (by decide)
theorem s1067 (h : Rules v units) : v a19 = false → v a20 = true → v a239 = false → False := h (.packet 0 2 7 8 1 false) (by decide)
theorem s1404 (h : Rules v units) : v a28 = true → v a35 = false → v a281 = true → False := h (.packet 0 3 4 11 1 true) (by decide)
theorem s1488 (h : Rules v units) : v a35 = true → v a56 = false → v a291 = true → False := h (.packet 0 3 5 11 3 true) (by decide)
theorem s1768 (h : Rules v units) : v a35 = true → v a91 = false → v a326 = true → False := h (.packet 0 3 10 11 3 true) (by decide)
theorem s3983 (h : Rules v units) : v a111 = false → v a161 = true → v a239 = false → False := h (.packet 1 2 7 8 3 false) (by decide)
theorem s3989 (h : Rules v units) : v a110 = false → v a162 = true → v a240 = false → False := h (.packet 1 2 7 9 2 false) (by decide)
theorem s6553 (h : Rules v units) : v a197 = false → v a198 = true → v a209 = false → False := h (.packet 2 3 4 5 0 false) (by decide)
theorem s6561 (h : Rules v units) : v a197 = false → v a199 = true → v a210 = false → False := h (.packet 2 3 4 6 0 false) (by decide)
theorem s6569 (h : Rules v units) : v a197 = false → v a200 = true → v a211 = false → False := h (.packet 2 3 4 7 0 false) (by decide)
theorem s7126 (h : Rules v units) : v a209 = true → v a225 = false → v a346 = true → False := h (.packet 2 4 5 11 2 true) (by decide)
theorem s7136 (h : Rules v units) : v a216 = true → v a226 = false → v a347 = true → False := h (.packet 2 4 5 12 3 true) (by decide)
theorem s7414 (h : Rules v units) : v a214 = true → v a261 = false → v a382 = true → False := h (.packet 2 4 10 12 2 true) (by decide)
theorem s7593 (h : Rules v units) : v a221 = false → v a222 = true → v a239 = false → False := h (.packet 2 5 7 8 0 false) (by decide)
theorem s7597 (h : Rules v units) : v a221 = false → v a239 = true → v a405 = false → False := h (.packet 2 5 7 8 2 false) (by decide)
theorem s7603 (h : Rules v units) : v a221 = false → v a223 = true → v a406 = false → False := h (.packet 2 5 7 9 1 false) (by decide)
theorem s7605 (h : Rules v units) : v a221 = false → v a240 = true → v a406 = false → False := h (.packet 2 5 7 9 2 false) (by decide)
theorem s7896 (h : Rules v units) : v a232 = true → v a240 = false → v a442 = true → False := h (.packet 2 6 7 9 3 true) (by decide)
theorem s7946 (h : Rules v units) : v a231 = true → v a232 = false → v a247 = true → False := h (.packet 2 6 8 9 0 true) (by decide)
theorem s8170 (h : Rules v units) : v a239 = true → v a240 = false → v a247 = true → False := h (.packet 2 7 8 9 0 true) (by decide)
theorem s8203 (h : Rules v units) : v a239 = false → v a244 = true → v a481 = false → False := h (.packet 2 7 8 13 1 false) (by decide)
theorem s8205 (h : Rules v units) : v a239 = false → v a251 = true → v a481 = false → False := h (.packet 2 7 8 13 2 false) (by decide)
theorem s8844 (h : Rules v units) : v a275 = true → v a276 = false → v a341 = true → False := h (.packet 3 4 5 6 1 true) (by decide)
theorem s9206 (h : Rules v units) : v a281 = true → v a331 = false → v a386 = true → False := h (.packet 3 4 11 12 2 true) (by decide)
theorem s9474 (h : Rules v units) : v a289 = true → v a290 = false → v a320 = true → False := h (.packet 3 5 9 10 0 true) (by decide)
theorem s9564 (h : Rules v units) : v a291 = true → v a292 = false → v a431 = true → False := h (.packet 3 5 11 12 1 true) (by decide)
theorem s10442 (h : Rules v units) : v a326 = true → v a327 = false → v a331 = true → False := h (.packet 3 10 11 12 0 true) (by decide)
theorem s10444 (h : Rules v units) : v a326 = true → v a327 = false → v a541 = true → False := h (.packet 3 10 11 12 1 true) (by decide)
theorem s10601 (h : Rules v units) : v a341 = false → v a342 = true → v a351 = false → False := h (.packet 4 5 6 7 0 false) (by decide)
theorem s10613 (h : Rules v units) : v a341 = false → v a352 = true → v a397 = false → False := h (.packet 4 5 6 8 2 false) (by decide)
theorem s10677 (h : Rules v units) : v a342 = false → v a360 = true → v a405 = false → False := h (.packet 4 5 7 8 2 false) (by decide)
theorem s10961 (h : Rules v units) : v a351 = false → v a352 = true → v a360 = false → False := h (.packet 4 6 7 8 0 false) (by decide)
theorem s11028 (h : Rules v units) : v a352 = true → v a353 = false → v a449 = true → False := h (.packet 4 6 8 9 1 true) (by decide)
theorem s11030 (h : Rules v units) : v a352 = true → v a368 = false → v a449 = true → False := h (.packet 4 6 8 9 2 true) (by decide)
theorem s11034 (h : Rules v units) : v a352 = true → v a354 = false → v a369 = true → False := h (.packet 4 6 8 10 0 true) (by decide)
theorem s11036 (h : Rules v units) : v a352 = true → v a354 = false → v a450 = true → False := h (.packet 4 6 8 10 1 true) (by decide)
theorem s11092 (h : Rules v units) : v a353 = true → v a355 = false → v a457 = true → False := h (.packet 4 6 9 11 1 true) (by decide)
theorem s11250 (h : Rules v units) : v a360 = true → v a361 = false → v a368 = true → False := h (.packet 4 7 8 9 0 true) (by decide)
theorem s11318 (h : Rules v units) : v a361 = true → v a376 = false → v a485 = true → False := h (.packet 4 7 9 11 2 true) (by decide)
theorem s11772 (h : Rules v units) : v a381 = true → v a383 = false → v a542 = true → False := h (.packet 4 10 11 13 1 true) (by decide)
theorem s12210 (h : Rules v units) : v a405 = true → v a406 = false → v a413 = true → False := h (.packet 5 7 8 9 0 true) (by decide)
theorem s12278 (h : Rules v units) : v a406 = true → v a421 = false → v a485 = true → False := h (.packet 5 7 9 11 2 true) (by decide)
theorem s12884 (h : Rules v units) : v a441 = true → v a442 = false → v a477 = true → False := h (.packet 6 7 8 9 1 true) (by decide)
theorem s12886 (h : Rules v units) : v a441 = true → v a449 = false → v a477 = true → False := h (.packet 6 7 8 9 2 true) (by decide)
theorem s12894 (h : Rules v units) : v a441 = true → v a450 = false → v a478 = true → False := h (.packet 6 7 8 10 2 true) (by decide)
theorem s12918 (h : Rules v units) : v a441 = true → v a453 = false → v a481 = true → False := h (.packet 6 7 8 13 2 true) (by decide)
theorem s12950 (h : Rules v units) : v a442 = true → v a457 = false → v a485 = true → False := h (.packet 6 7 9 11 2 true) (by decide)
theorem s12966 (h : Rules v units) : v a442 = true → v a459 = false → v a487 = true → False := h (.packet 6 7 9 13 2 true) (by decide)
theorem s13171 (h : Rules v units) : v a450 = false → v a453 = true → v a513 = false → False := h (.packet 6 8 10 13 1 false) (by decide)
theorem s13175 (h : Rules v units) : v a453 = false → v a464 = true → v a513 = false → False := h (.packet 6 8 10 13 3 false) (by decide)
theorem s13261 (h : Rules v units) : v a453 = false → v a475 = true → v a524 = false → False := h (.packet 6 8 13 15 2 false) (by decide)
theorem s13567 (h : Rules v units) : v a479 = false → v a485 = true → v a506 = false → False := h (.packet 7 8 9 11 3 false) (by decide)
theorem s13603 (h : Rules v units) : v a478 = false → v a479 = true → v a511 = false → False := h (.packet 7 8 10 11 1 false) (by decide)
theorem s13619 (h : Rules v units) : v a478 = false → v a481 = true → v a513 = false → False := h (.packet 7 8 10 13 1 false) (by decide)
theorem s13623 (h : Rules v units) : v a481 = false → v a492 = true → v a513 = false → False := h (.packet 7 8 10 13 3 false) (by decide)
theorem s13699 (h : Rules v units) : v a481 = false → v a482 = true → v a523 = false → False := h (.packet 7 8 13 14 1 false) (by decide)
theorem s13701 (h : Rules v units) : v a481 = false → v a502 = true → v a523 = false → False := h (.packet 7 8 13 14 2 false) (by decide)
theorem s13709 (h : Rules v units) : v a481 = false → v a503 = true → v a524 = false → False := h (.packet 7 8 13 15 2 false) (by decide)
theorem s13717 (h : Rules v units) : v a482 = false → v a504 = true → v a525 = false → False := h (.packet 7 8 14 15 2 false) (by decide)
theorem s14205 (h : Rules v units) : v a516 = false → v a520 = true → v a551 = false → False := h (.packet 8 11 12 13 2 false) (by decide)
theorem s14286 (h : Rules v units) : v a526 = true → v a531 = false → v a541 = true → False := h (.packet 9 10 11 12 2 true) (by decide)
theorem s14365 (h : Rules v units) : v a531 = false → v a535 = true → v a551 = false → False := h (.packet 9 11 12 13 2 false) (by decide)
theorem s14445 (h : Rules v units) : v a541 = false → v a545 = true → v a551 = false → False := h (.packet 10 11 12 13 2 false) (by decide)
theorem s14562 (h : Rules v units) : v a1 = true → v a106 = true → v a198 = true → False := h (.noTrue5 0 1 2 3 5) (by decide)
theorem s14566 (h : Rules v units) : v a1 = true → v a106 = true → v a202 = true → False := h (.noTrue5 0 1 2 3 9) (by decide)
theorem s14567 (h : Rules v units) : v a1 = true → v a106 = true → v a203 = true → False := h (.noTrue5 0 1 2 3 10) (by decide)
theorem s14568 (h : Rules v units) : v a1 = true → v a106 = true → v a204 = true → False := h (.noTrue5 0 1 2 3 11) (by decide)
theorem s14569 (h : Rules v units) : v a1 = true → v a106 = true → v a205 = true → False := h (.noTrue5 0 1 2 3 12) (by decide)
theorem s14584 (h : Rules v units) : v a1 = true → v a108 = true → v a220 = true → False := h (.noTrue5 0 1 2 5 6) (by decide)
theorem s14588 (h : Rules v units) : v a1 = true → v a108 = true → v a224 = true → False := h (.noTrue5 0 1 2 5 10) (by decide)
theorem s14589 (h : Rules v units) : v a1 = true → v a108 = true → v a225 = true → False := h (.noTrue5 0 1 2 5 11) (by decide)
theorem s14590 (h : Rules v units) : v a1 = true → v a108 = true → v a226 = true → False := h (.noTrue5 0 1 2 5 12) (by decide)
theorem s14611 (h : Rules v units) : v a1 = true → v a111 = true → v a247 = true → False := h (.noTrue5 0 1 2 8 9) (by decide)
theorem s14625 (h : Rules v units) : v a1 = true → v a113 = true → v a261 = true → False := h (.noTrue5 0 1 2 10 12) (by decide)
theorem s14639 (h : Rules v units) : v a2 = true → v a119 = true → v a275 = true → False := h (.noTrue5 0 1 3 4 5) (by decide)
theorem s14644 (h : Rules v units) : v a2 = true → v a119 = true → v a280 = true → False := h (.noTrue5 0 1 3 4 10) (by decide)
theorem s14646 (h : Rules v units) : v a2 = true → v a119 = true → v a282 = true → False := h (.noTrue5 0 1 3 4 12) (by decide)
theorem s14663 (h : Rules v units) : v a2 = true → v a121 = true → v a299 = true → False := h (.noTrue5 0 1 3 6 10) (by decide)
theorem s14711 (h : Rules v units) : v a3 = true → v a131 = true → v a347 = true → False := h (.noTrue5 0 1 4 5 12) (by decide)
theorem s14942 (h : Rules v units) : v a15 = true → v a198 = true → v a292 = true → False := h (.noTrue5 0 2 3 5 12) (by decide)
theorem s15135 (h : Rules v units) : v a19 = true → v a240 = true → v a485 = true → False := h (.noTrue5 0 2 7 9 11) (by decide)
theorem s15215 (h : Rules v units) : v a28 = true → v a275 = true → v a345 = true → False := h (.noTrue5 0 3 4 5 10) (by decide)
theorem s15216 (h : Rules v units) : v a28 = true → v a275 = true → v a346 = true → False := h (.noTrue5 0 3 4 5 11) (by decide)
theorem s15217 (h : Rules v units) : v a28 = true → v a275 = true → v a347 = true → False := h (.noTrue5 0 3 4 5 12) (by decide)
theorem s15238 (h : Rules v units) : v a28 = true → v a278 = true → v a368 = true → False := h (.noTrue5 0 3 4 8 9) (by decide)
theorem s15246 (h : Rules v units) : v a28 = true → v a279 = true → v a376 = true → False := h (.noTrue5 0 3 4 9 11) (by decide)
theorem s15252 (h : Rules v units) : v a28 = true → v a280 = true → v a382 = true → False := h (.noTrue5 0 3 4 10 12) (by decide)
theorem s15256 (h : Rules v units) : v a28 = true → v a281 = true → v a386 = true → False := h (.noTrue5 0 3 4 11 12) (by decide)
theorem s15484 (h : Rules v units) : v a41 = true → v a352 = true → v a449 = true → False := h (.noTrue5 0 4 6 8 9) (by decide)
theorem s15512 (h : Rules v units) : v a42 = true → v a360 = true → v a477 = true → False := h (.noTrue5 0 4 7 8 9) (by decide)
theorem s15707 (h : Rules v units) : v a56 = true → v a431 = true → v a552 = true → False := h (.noTrue5 0 5 11 12 14) (by decide)
theorem s15912 (h : Rules v units) : v a91 = true → v a541 = true → v a552 = true → False := h (.noTrue5 0 10 11 12 14) (by decide)
theorem s15996 (h : Rules v units) : v a107 = true → v a209 = true → v a345 = true → False := h (.noTrue5 1 2 4 5 10) (by decide)
theorem s15997 (h : Rules v units) : v a107 = true → v a209 = true → v a346 = true → False := h (.noTrue5 1 2 4 5 11) (by decide)
theorem s15998 (h : Rules v units) : v a107 = true → v a209 = true → v a347 = true → False := h (.noTrue5 1 2 4 5 12) (by decide)
theorem s16027 (h : Rules v units) : v a107 = true → v a213 = true → v a376 = true → False := h (.noTrue5 1 2 4 9 11) (by decide)
theorem s16033 (h : Rules v units) : v a107 = true → v a214 = true → v a382 = true → False := h (.noTrue5 1 2 4 10 12) (by decide)
theorem s16037 (h : Rules v units) : v a107 = true → v a215 = true → v a386 = true → False := h (.noTrue5 1 2 4 11 12) (by decide)
theorem s16128 (h : Rules v units) : v a110 = true → v a239 = true → v a477 = true → False := h (.noTrue5 1 2 7 8 9) (by decide)
theorem s16136 (h : Rules v units) : v a110 = true → v a240 = true → v a485 = true → False := h (.noTrue5 1 2 7 9 11) (by decide)
theorem s16216 (h : Rules v units) : v a119 = true → v a275 = true → v a345 = true → False := h (.noTrue5 1 3 4 5 10) (by decide)
theorem s16218 (h : Rules v units) : v a119 = true → v a275 = true → v a347 = true → False := h (.noTrue5 1 3 4 5 12) (by decide)
theorem s16247 (h : Rules v units) : v a119 = true → v a279 = true → v a376 = true → False := h (.noTrue5 1 3 4 9 11) (by decide)
theorem s16253 (h : Rules v units) : v a119 = true → v a280 = true → v a382 = true → False := h (.noTrue5 1 3 4 10 12) (by decide)
theorem s16270 (h : Rules v units) : v a120 = true → v a286 = true → v a399 = true → False := h (.noTrue5 1 3 5 6 10) (by decide)
theorem s16320 (h : Rules v units) : v a121 = true → v a297 = true → v a449 = true → False := h (.noTrue5 1 3 6 8 9) (by decide)
theorem s16328 (h : Rules v units) : v a121 = true → v a298 = true → v a457 = true → False := h (.noTrue5 1 3 6 9 11) (by decide)
theorem s16334 (h : Rules v units) : v a121 = true → v a299 = true → v a463 = true → False := h (.noTrue5 1 3 6 10 12) (by decide)
theorem s16338 (h : Rules v units) : v a121 = true → v a300 = true → v a467 = true → False := h (.noTrue5 1 3 6 11 12) (by decide)
theorem s16485 (h : Rules v units) : v a132 = true → v a352 = true → v a449 = true → False := h (.noTrue5 1 4 6 8 9) (by decide)
theorem s17200 (h : Rules v units) : v a210 = true → v a352 = true → v a449 = true → False := h (.noTrue5 2 4 6 8 9) (by decide)
theorem s17228 (h : Rules v units) : v a211 = true → v a360 = true → v a477 = true → False := h (.noTrue5 2 4 7 8 9) (by decide)
theorem s17667 (h : Rules v units) : v a275 = true → v a344 = true → v a421 = true → False := h (.noTrue5 3 4 5 9 11) (by decide)
theorem s17673 (h : Rules v units) : v a275 = true → v a345 = true → v a427 = true → False := h (.noTrue5 3 4 5 10 12) (by decide)
theorem s17677 (h : Rules v units) : v a275 = true → v a346 = true → v a431 = true → False := h (.noTrue5 3 4 5 11 12) (by decide)
theorem s17695 (h : Rules v units) : v a276 = true → v a352 = true → v a449 = true → False := h (.noTrue5 3 4 6 8 9) (by decide)
theorem s17723 (h : Rules v units) : v a277 = true → v a360 = true → v a477 = true → False := h (.noTrue5 3 4 7 8 9) (by decide)
theorem s17772 (h : Rules v units) : v a279 = true → v a375 = true → v a526 = true → False := h (.noTrue5 3 4 9 10 11) (by decide)
theorem s17782 (h : Rules v units) : v a279 = true → v a377 = true → v a536 = true → False := h (.noTrue5 3 4 9 12 14) (by decide)
theorem s17787 (h : Rules v units) : v a280 = true → v a381 = true → v a541 = true → False := h (.noTrue5 3 4 10 11 12) (by decide)
theorem s17799 (h : Rules v units) : v a281 = true → v a386 = true → v a553 = true → False := h (.noTrue5 3 4 11 12 15) (by decide)
theorem s17800 (h : Rules v units) : v a281 = true → v a387 = true → v a554 = true → False := h (.noTrue5 3 4 11 13 14) (by decide)
theorem s17829 (h : Rules v units) : v a286 = true → v a399 = true → v a463 = true → False := h (.noTrue5 3 5 6 10 12) (by decide)
theorem s17843 (h : Rules v units) : v a287 = true → v a405 = true → v a477 = true → False := h (.noTrue5 3 5 7 8 9) (by decide)
theorem s17892 (h : Rules v units) : v a289 = true → v a420 = true → v a526 = true → False := h (.noTrue5 3 5 9 10 11) (by decide)
theorem s17902 (h : Rules v units) : v a289 = true → v a422 = true → v a536 = true → False := h (.noTrue5 3 5 9 12 14) (by decide)
theorem s17907 (h : Rules v units) : v a290 = true → v a426 = true → v a541 = true → False := h (.noTrue5 3 5 10 11 12) (by decide)
theorem s17918 (h : Rules v units) : v a291 = true → v a431 = true → v a552 = true → False := h (.noTrue5 3 5 11 12 14) (by decide)
theorem s17920 (h : Rules v units) : v a291 = true → v a432 = true → v a554 = true → False := h (.noTrue5 3 5 11 13 14) (by decide)
theorem s17923 (h : Rules v units) : v a292 = true → v a435 = true → v a557 = true → False := h (.noTrue5 3 5 12 13 14) (by decide)
theorem s17927 (h : Rules v units) : v a296 = true → v a441 = true → v a477 = true → False := h (.noTrue5 3 6 7 8 9) (by decide)
theorem s18123 (h : Rules v units) : v a326 = true → v a541 = true → v a552 = true → False := h (.noTrue5 3 10 11 12 14) (by decide)
theorem s18124 (h : Rules v units) : v a326 = true → v a541 = true → v a553 = true → False := h (.noTrue5 3 10 11 12 15) (by decide)
theorem s18125 (h : Rules v units) : v a326 = true → v a542 = true → v a554 = true → False := h (.noTrue5 3 10 11 13 14) (by decide)
theorem s18128 (h : Rules v units) : v a327 = true → v a545 = true → v a557 = true → False := h (.noTrue5 3 10 12 13 14) (by decide)
theorem s18134 (h : Rules v units) : v a331 = true → v a552 = true → v a559 = true → False := h (.noTrue5 3 11 12 14 15) (by decide)
theorem s18136 (h : Rules v units) : v a335 = true → v a557 = true → v a560 = true → False := h (.noTrue5 3 12 13 14 15) (by decide)
theorem s18145 (h : Rules v units) : v a341 = true → v a397 = true → v a449 = true → False := h (.noTrue5 4 5 6 8 9) (by decide)
theorem s18153 (h : Rules v units) : v a341 = true → v a398 = true → v a457 = true → False := h (.noTrue5 4 5 6 9 11) (by decide)
theorem s18159 (h : Rules v units) : v a341 = true → v a399 = true → v a463 = true → False := h (.noTrue5 4 5 6 10 12) (by decide)
theorem s18163 (h : Rules v units) : v a341 = true → v a400 = true → v a467 = true → False := h (.noTrue5 4 5 6 11 12) (by decide)
theorem s18173 (h : Rules v units) : v a342 = true → v a405 = true → v a477 = true → False := h (.noTrue5 4 5 7 8 9) (by decide)
theorem s18181 (h : Rules v units) : v a342 = true → v a406 = true → v a485 = true → False := h (.noTrue5 4 5 7 9 11) (by decide)
theorem s18257 (h : Rules v units) : v a351 = true → v a441 = true → v a477 = true → False := h (.noTrue5 4 6 7 8 9) (by decide)
theorem s18291 (h : Rules v units) : v a352 = true → v a450 = true → v a511 = true → False := h (.noTrue5 4 6 8 10 11) (by decide)
theorem s18303 (h : Rules v units) : v a352 = true → v a453 = true → v a523 = true → False := h (.noTrue5 4 6 8 13 14) (by decide)
theorem s18306 (h : Rules v units) : v a353 = true → v a456 = true → v a526 = true → False := h (.noTrue5 4 6 9 10 11) (by decide)
theorem s18316 (h : Rules v units) : v a353 = true → v a458 = true → v a536 = true → False := h (.noTrue5 4 6 9 12 14) (by decide)
theorem s18321 (h : Rules v units) : v a354 = true → v a462 = true → v a541 = true → False := h (.noTrue5 4 6 10 11 12) (by decide)
theorem s18332 (h : Rules v units) : v a355 = true → v a467 = true → v a552 = true → False := h (.noTrue5 4 6 11 12 14) (by decide)
theorem s18333 (h : Rules v units) : v a355 = true → v a467 = true → v a553 = true → False := h (.noTrue5 4 6 11 12 15) (by decide)
theorem s18334 (h : Rules v units) : v a355 = true → v a468 = true → v a554 = true → False := h (.noTrue5 4 6 11 13 14) (by decide)
theorem s18347 (h : Rules v units) : v a360 = true → v a478 = true → v a511 = true → False := h (.noTrue5 4 7 8 10 11) (by decide)
theorem s18348 (h : Rules v units) : v a360 = true → v a478 = true → v a512 = true → False := h (.noTrue5 4 7 8 10 12) (by decide)
theorem s18352 (h : Rules v units) : v a360 = true → v a479 = true → v a516 = true → False := h (.noTrue5 4 7 8 11 12) (by decide)
theorem s18359 (h : Rules v units) : v a360 = true → v a481 = true → v a523 = true → False := h (.noTrue5 4 7 8 13 14) (by decide)
theorem s18367 (h : Rules v units) : v a361 = true → v a485 = true → v a531 = true → False := h (.noTrue5 4 7 9 11 12) (by decide)
theorem s18368 (h : Rules v units) : v a361 = true → v a485 = true → v a532 = true → False := h (.noTrue5 4 7 9 11 13) (by decide)
theorem s18369 (h : Rules v units) : v a361 = true → v a485 = true → v a533 = true → False := h (.noTrue5 4 7 9 11 14) (by decide)
theorem s18370 (h : Rules v units) : v a361 = true → v a485 = true → v a534 = true → False := h (.noTrue5 4 7 9 11 15) (by decide)
theorem s18372 (h : Rules v units) : v a361 = true → v a486 = true → v a536 = true → False := h (.noTrue5 4 7 9 12 14) (by decide)
theorem s18454 (h : Rules v units) : v a381 = true → v a541 = true → v a553 = true → False := h (.noTrue5 4 10 11 12 15) (by decide)
theorem s18455 (h : Rules v units) : v a381 = true → v a542 = true → v a554 = true → False := h (.noTrue5 4 10 11 13 14) (by decide)
theorem s18461 (h : Rules v units) : v a383 = true → v a548 = true → v a560 = true → False := h (.noTrue5 4 10 13 14 15) (by decide)
theorem s18466 (h : Rules v units) : v a390 = true → v a557 = true → v a560 = true → False := h (.noTrue5 4 12 13 14 15) (by decide)
theorem s18467 (h : Rules v units) : v a396 = true → v a441 = true → v a477 = true → False := h (.noTrue5 5 6 7 8 9) (by decide)
theorem s18647 (h : Rules v units) : v a420 = true → v a527 = true → v a546 = true → False := h (.noTrue5 5 9 10 12 14) (by decide)
theorem s18660 (h : Rules v units) : v a422 = true → v a536 = true → v a559 = true → False := h (.noTrue5 5 9 12 14 15) (by decide)
theorem s18663 (h : Rules v units) : v a426 = true → v a541 = true → v a552 = true → False := h (.noTrue5 5 10 11 12 14) (by decide)
theorem s18664 (h : Rules v units) : v a426 = true → v a541 = true → v a553 = true → False := h (.noTrue5 5 10 11 12 15) (by decide)
theorem s18665 (h : Rules v units) : v a426 = true → v a542 = true → v a554 = true → False := h (.noTrue5 5 10 11 13 14) (by decide)
theorem s18671 (h : Rules v units) : v a428 = true → v a548 = true → v a560 = true → False := h (.noTrue5 5 10 13 14 15) (by decide)
theorem s18674 (h : Rules v units) : v a431 = true → v a552 = true → v a559 = true → False := h (.noTrue5 5 11 12 14 15) (by decide)
theorem s18676 (h : Rules v units) : v a435 = true → v a557 = true → v a560 = true → False := h (.noTrue5 5 12 13 14 15) (by decide)
theorem s18677 (h : Rules v units) : v a441 = true → v a477 = true → v a505 = true → False := h (.noTrue5 6 7 8 9 10) (by decide)
theorem s18678 (h : Rules v units) : v a441 = true → v a477 = true → v a506 = true → False := h (.noTrue5 6 7 8 9 11) (by decide)
theorem s18679 (h : Rules v units) : v a441 = true → v a477 = true → v a507 = true → False := h (.noTrue5 6 7 8 9 12) (by decide)
theorem s18683 (h : Rules v units) : v a441 = true → v a478 = true → v a511 = true → False := h (.noTrue5 6 7 8 10 11) (by decide)
theorem s18698 (h : Rules v units) : v a442 = true → v a484 = true → v a526 = true → False := h (.noTrue5 6 7 9 10 11) (by decide)
theorem s18917 (h : Rules v units) : v a528 = true → v a548 = true → v a560 = true → False := h (.noTrue5 9 10 13 14 15) (by decide)
theorem s18925 (h : Rules v units) : v a541 = true → v a552 = true → v a559 = true → False := h (.noTrue5 10 11 12 14 15) (by decide)
theorem s18927 (h : Rules v units) : v a545 = true → v a557 = true → v a560 = true → False := h (.noTrue5 10 12 13 14 15) (by decide)
theorem s19005 (h : Rules v units) : v a1 = false → v a107 = false → v a210 = false → v a351 = false → False := h (.noFalse6 0 1 2 4 6 7) (by decide)
theorem s19135 (h : Rules v units) : v a1 = false → v a110 = false → v a239 = false → v a481 = false → False := h (.noFalse6 0 1 2 7 8 13) (by decide)
theorem s19137 (h : Rules v units) : v a1 = false → v a110 = false → v a239 = false → v a483 = false → False := h (.noFalse6 0 1 2 7 8 15) (by decide)
theorem s19146 (h : Rules v units) : v a1 = false → v a110 = false → v a241 = false → v a492 = false → False := h (.noFalse6 0 1 2 7 10 13) (by decide)
theorem s19156 (h : Rules v units) : v a1 = false → v a110 = false → v a244 = false → v a502 = false → False := h (.noFalse6 0 1 2 7 13 14) (by decide)
theorem s19157 (h : Rules v units) : v a1 = false → v a110 = false → v a244 = false → v a503 = false → False := h (.noFalse6 0 1 2 7 13 15) (by decide)
theorem s19158 (h : Rules v units) : v a1 = false → v a110 = false → v a245 = false → v a504 = false → False := h (.noFalse6 0 1 2 7 14 15) (by decide)
theorem s19177 (h : Rules v units) : v a1 = false → v a111 = false → v a251 = false → v a523 = false → False := h (.noFalse6 0 1 2 8 13 14) (by decide)
theorem s19812 (h : Rules v units) : v a6 = false → v a161 = false → v a478 = false → v a513 = false → False := h (.noFalse6 0 1 7 8 10 13) (by decide)
theorem s19822 (h : Rules v units) : v a6 = false → v a161 = false → v a481 = false → v a523 = false → False := h (.noFalse6 0 1 7 8 13 14) (by decide)
theorem s19823 (h : Rules v units) : v a6 = false → v a161 = false → v a481 = false → v a524 = false → False := h (.noFalse6 0 1 7 8 13 15) (by decide)
theorem s19885 (h : Rules v units) : v a7 = false → v a171 = false → v a516 = false → v a551 = false → False := h (.noFalse6 0 1 8 11 12 13) (by decide)
theorem s19894 (h : Rules v units) : v a7 = false → v a173 = false → v a523 = false → v a560 = false → False := h (.noFalse6 0 1 8 13 14 15) (by decide)
theorem s19905 (h : Rules v units) : v a8 = false → v a177 = false → v a531 = false → v a551 = false → False := h (.noFalse6 0 1 9 11 12 13) (by decide)
theorem s19940 (h : Rules v units) : v a15 = false → v a197 = false → v a276 = false → v a351 = false → False := h (.noFalse6 0 2 3 4 6 7) (by decide)
theorem s20527 (h : Rules v units) : v a19 = false → v a239 = false → v a478 = false → v a513 = false → False := h (.noFalse6 0 2 7 8 10 13) (by decide)
theorem s20537 (h : Rules v units) : v a19 = false → v a239 = false → v a481 = false → v a523 = false → False := h (.noFalse6 0 2 7 8 13 14) (by decide)
theorem s20600 (h : Rules v units) : v a20 = false → v a249 = false → v a516 = false → v a551 = false → False := h (.noFalse6 0 2 8 11 12 13) (by decide)
theorem s20609 (h : Rules v units) : v a20 = false → v a251 = false → v a523 = false → v a560 = false → False := h (.noFalse6 0 2 8 13 14 15) (by decide)
theorem s21399 (h : Rules v units) : v a42 = false → v a365 = false → v a502 = false → v a560 = false → False := h (.noFalse6 0 4 7 13 14 15) (by decide)
theorem s21840 (h : Rules v units) : v a70 = false → v a481 = false → v a523 = false → v a560 = false → False := h (.noFalse6 0 7 8 13 14 15) (by decide)
theorem s21886 (h : Rules v units) : v a78 = false → v a506 = false → v a531 = false → v a551 = false → False := h (.noFalse6 0 8 9 11 12 13) (by decide)
theorem s21896 (h : Rules v units) : v a79 = false → v a511 = false → v a541 = false → v a551 = false → False := h (.noFalse6 0 8 10 11 12 13) (by decide)
theorem s21942 (h : Rules v units) : v a106 = false → v a197 = false → v a276 = false → v a351 = false → False := h (.noFalse6 1 2 3 4 6 7) (by decide)
theorem s22473 (h : Rules v units) : v a109 = false → v a231 = false → v a450 = false → v a513 = false → False := h (.noFalse6 1 2 6 8 10 13) (by decide)
theorem s22529 (h : Rules v units) : v a110 = false → v a239 = false → v a478 = false → v a513 = false → False := h (.noFalse6 1 2 7 8 10 13) (by decide)
theorem s22536 (h : Rules v units) : v a110 = false → v a239 = false → v a480 = false → v a520 = false → False := h (.noFalse6 1 2 7 8 12 13) (by decide)
theorem s22539 (h : Rules v units) : v a110 = false → v a239 = false → v a481 = false → v a523 = false → False := h (.noFalse6 1 2 7 8 13 14) (by decide)
theorem s22540 (h : Rules v units) : v a110 = false → v a239 = false → v a481 = false → v a524 = false → False := h (.noFalse6 1 2 7 8 13 15) (by decide)
theorem s22541 (h : Rules v units) : v a110 = false → v a239 = false → v a482 = false → v a525 = false → False := h (.noFalse6 1 2 7 8 14 15) (by decide)
theorem s22551 (h : Rules v units) : v a110 = false → v a240 = false → v a486 = false → v a535 = false → False := h (.noFalse6 1 2 7 9 12 13) (by decide)
theorem s22576 (h : Rules v units) : v a110 = false → v a244 = false → v a502 = false → v a560 = false → False := h (.noFalse6 1 2 7 13 14 15) (by decide)
theorem s22602 (h : Rules v units) : v a111 = false → v a249 = false → v a516 = false → v a551 = false → False := h (.noFalse6 1 2 8 11 12 13) (by decide)
theorem s22611 (h : Rules v units) : v a111 = false → v a251 = false → v a523 = false → v a560 = false → False := h (.noFalse6 1 2 8 13 14 15) (by decide)
theorem s23888 (h : Rules v units) : v a169 = false → v a506 = false → v a531 = false → v a551 = false → False := h (.noFalse6 1 8 9 11 12 13) (by decide)
theorem s23898 (h : Rules v units) : v a170 = false → v a511 = false → v a541 = false → v a551 = false → False := h (.noFalse6 1 8 10 11 12 13) (by decide)
theorem s23934 (h : Rules v units) : v a197 = false → v a275 = false → v a341 = false → v a396 = false → False := h (.noFalse6 2 3 4 5 6 7) (by decide)
theorem s23948 (h : Rules v units) : v a197 = false → v a275 = false → v a342 = false → v a410 = false → False := h (.noFalse6 2 3 4 5 7 13) (by decide)
theorem s23949 (h : Rules v units) : v a197 = false → v a275 = false → v a342 = false → v a411 = false → False := h (.noFalse6 2 3 4 5 7 14) (by decide)
theorem s23950 (h : Rules v units) : v a197 = false → v a275 = false → v a342 = false → v a412 = false → False := h (.noFalse6 2 3 4 5 7 15) (by decide)
theorem s23984 (h : Rules v units) : v a197 = false → v a276 = false → v a351 = false → v a446 = false → False := h (.noFalse6 2 3 4 6 7 13) (by decide)
theorem s23985 (h : Rules v units) : v a197 = false → v a276 = false → v a351 = false → v a447 = false → False := h (.noFalse6 2 3 4 6 7 14) (by decide)
theorem s23986 (h : Rules v units) : v a197 = false → v a276 = false → v a351 = false → v a448 = false → False := h (.noFalse6 2 3 4 6 7 15) (by decide)
theorem s24002 (h : Rules v units) : v a197 = false → v a276 = false → v a354 = false → v a464 = false → False := h (.noFalse6 2 3 4 6 10 13) (by decide)
theorem s24013 (h : Rules v units) : v a197 = false → v a276 = false → v a357 = false → v a475 = false → False := h (.noFalse6 2 3 4 6 13 15) (by decide)
theorem s24040 (h : Rules v units) : v a197 = false → v a277 = false → v a365 = false → v a502 = false → False := h (.noFalse6 2 3 4 7 13 14) (by decide)
theorem s24041 (h : Rules v units) : v a197 = false → v a277 = false → v a365 = false → v a503 = false → False := h (.noFalse6 2 3 4 7 13 15) (by decide)
theorem s24042 (h : Rules v units) : v a197 = false → v a277 = false → v a366 = false → v a504 = false → False := h (.noFalse6 2 3 4 7 14 15) (by decide)
theorem s24051 (h : Rules v units) : v a197 = false → v a278 = false → v a369 = false → v a513 = false → False := h (.noFalse6 2 3 4 8 10 13) (by decide)
theorem s24255 (h : Rules v units) : v a199 = false → v a297 = false → v a450 = false → v a513 = false → False := h (.noFalse6 2 3 6 8 10 13) (by decide)
theorem s24265 (h : Rules v units) : v a199 = false → v a297 = false → v a453 = false → v a523 = false → False := h (.noFalse6 2 3 6 8 13 14) (by decide)
theorem s24321 (h : Rules v units) : v a200 = false → v a305 = false → v a481 = false → v a523 = false → False := h (.noFalse6 2 3 7 8 13 14) (by decide)
theorem s24851 (h : Rules v units) : v a221 = false → v a405 = false → v a478 = false → v a513 = false → False := h (.noFalse6 2 5 7 8 10 13) (by decide)
theorem s24861 (h : Rules v units) : v a221 = false → v a405 = false → v a481 = false → v a523 = false → False := h (.noFalse6 2 5 7 8 13 14) (by decide)
theorem s24862 (h : Rules v units) : v a221 = false → v a405 = false → v a481 = false → v a524 = false → False := h (.noFalse6 2 5 7 8 13 15) (by decide)
theorem s24863 (h : Rules v units) : v a221 = false → v a405 = false → v a482 = false → v a525 = false → False := h (.noFalse6 2 5 7 8 14 15) (by decide)
theorem s24873 (h : Rules v units) : v a221 = false → v a406 = false → v a486 = false → v a535 = false → False := h (.noFalse6 2 5 7 9 12 13) (by decide)
theorem s24876 (h : Rules v units) : v a221 = false → v a406 = false → v a487 = false → v a538 = false → False := h (.noFalse6 2 5 7 9 13 14) (by decide)
theorem s24933 (h : Rules v units) : v a222 = false → v a417 = false → v a523 = false → v a560 = false → False := h (.noFalse6 2 5 8 13 14 15) (by decide)
theorem s24944 (h : Rules v units) : v a223 = false → v a421 = false → v a531 = false → v a551 = false → False := h (.noFalse6 2 5 9 11 12 13) (by decide)
theorem s25129 (h : Rules v units) : v a239 = false → v a481 = false → v a523 = false → v a560 = false → False := h (.noFalse6 2 7 8 13 14 15) (by decide)
theorem s25175 (h : Rules v units) : v a247 = false → v a506 = false → v a531 = false → v a551 = false → False := h (.noFalse6 2 8 9 11 12 13) (by decide)
theorem s25185 (h : Rules v units) : v a248 = false → v a511 = false → v a541 = false → v a551 = false → False := h (.noFalse6 2 8 10 11 12 13) (by decide)
theorem s26681 (h : Rules v units) : v a413 = false → v a506 = false → v a531 = false → v a551 = false → False := h (.noFalse6 5 8 9 11 12 13) (by decide)
theorem s26909 (h : Rules v units) : v a505 = false → v a526 = false → v a541 = false → v a551 = false → False := h (.noFalse6 8 9 10 11 12 13) (by decide)
theorem s26919 (h : Rules v units) : v a506 = false → v a531 = false → v a551 = false → v a557 = false → False := h (.noFalse6 8 9 11 12 13 14) (by decide)
theorem s26922 (h : Rules v units) : v a506 = false → v a532 = false → v a554 = false → v a560 = false → False := h (.noFalse6 8 9 11 13 14 15) (by decide)
theorem s26982 (h : Rules v units) : v a806 = true → v a686 = true → False := h (.joined44 0 6) (by decide)
theorem s26989 (h : Rules v units) : v a1 = true → v a109 = true → v a806 = false → False := h (.end4True 0 1 2 6) (by decide)
theorem s26992 (h : Rules v units) : v a2 = false → v a121 = false → v a686 = false → False := h (.end4False 0 1 3 6) (by decide)
theorem s27001 (h : Rules v units) : v a17 = true → v a220 = true → v a806 = false → False := h (.end4True 0 2 5 6) (by decide)
theorem s27004 (h : Rules v units) : v a28 = false → v a276 = false → v a686 = false → False := h (.end4False 0 3 4 6) (by decide)
theorem s27019 (h : Rules v units) : v a807 = true → v a687 = true → False := h (.joined44 0 7) (by decide)
theorem s27020 (h : Rules v units) : v a567 = true → v a927 = true → False := h (.joined35 0 7) (by decide)
theorem s27021 (h : Rules v units) : v a6 = true → v a567 = false → False := h (.end3True 0 1 7) (by decide)
theorem s27022 (h : Rules v units) : v a19 = true → v a567 = false → False := h (.end3True 0 2 7) (by decide)
theorem s27027 (h : Rules v units) : v a1 = true → v a110 = true → v a807 = false → False := h (.end4True 0 1 2 7) (by decide)
theorem s27047 (h : Rules v units) : v a29 = true → v a287 = true → v a807 = false → False := h (.end4True 0 3 5 7) (by decide)
theorem s27054 (h : Rules v units) : v a41 = false → v a351 = false → v a687 = false → False := h (.end4False 0 4 6 7) (by decide)
theorem s27062 (h : Rules v units) : v a2 = false → v a120 = false → v a287 = false → v a927 = false → False := h (.end5False 0 1 3 5 7) (by decide)
theorem s27063 (h : Rules v units) : v a2 = false → v a121 = false → v a296 = false → v a927 = false → False := h (.end5False 0 1 3 6 7) (by decide)
theorem s27074 (h : Rules v units) : v a28 = false → v a276 = false → v a351 = false → v a927 = false → False := h (.end5False 0 3 4 6 7) (by decide)
theorem s27078 (h : Rules v units) : v a568 = true → v a928 = true → False := h (.joined35 0 8) (by decide)
theorem s27080 (h : Rules v units) : v a20 = true → v a568 = false → False := h (.end3True 0 2 8) (by decide)
theorem s27085 (h : Rules v units) : v a70 = true → v a568 = false → False := h (.end3True 0 7 8) (by decide)
theorem s27130 (h : Rules v units) : v a1 = false → v a108 = false → v a222 = false → v a928 = false → False := h (.end5False 0 1 2 5 8) (by decide)
theorem s27134 (h : Rules v units) : v a2 = false → v a120 = false → v a288 = false → v a928 = false → False := h (.end5False 0 1 3 5 8) (by decide)
theorem s27163 (h : Rules v units) : v a809 = true → v a689 = true → False := h (.joined44 0 9) (by decide)
theorem s27164 (h : Rules v units) : v a569 = true → v a929 = true → False := h (.joined35 0 9) (by decide)
theorem s27172 (h : Rules v units) : v a78 = true → v a569 = false → False := h (.end3True 0 8 9) (by decide)
theorem s27197 (h : Rules v units) : v a20 = true → v a247 = true → v a809 = false → False := h (.end4True 0 2 8 9) (by decide)
theorem s27202 (h : Rules v units) : v a29 = false → v a289 = false → v a689 = false → False := h (.end4False 0 3 5 9) (by decide)
theorem s27233 (h : Rules v units) : v a1 = false → v a110 = false → v a240 = false → v a929 = false → False := h (.end5False 0 1 2 7 9) (by decide)
theorem s27260 (h : Rules v units) : v a17 = false → v a221 = false → v a406 = false → v a929 = false → False := h (.end5False 0 2 5 7 9) (by decide)
theorem s27286 (h : Rules v units) : v a570 = true → v a930 = true → False := h (.joined35 0 10) (by decide)
theorem s27294 (h : Rules v units) : v a79 = true → v a570 = false → False := h (.end3True 0 8 10) (by decide)
theorem s27372 (h : Rules v units) : v a1 = false → v a110 = false → v a241 = false → v a930 = false → False := h (.end5False 0 1 2 7 10) (by decide)
theorem s27392 (h : Rules v units) : v a5 = false → v a154 = false → v a456 = false → v a930 = false → False := h (.end5False 0 1 6 9 10) (by decide)
theorem s27394 (h : Rules v units) : v a6 = false → v a162 = false → v a484 = false → v a930 = false → False := h (.end5False 0 1 7 9 10) (by decide)
theorem s27415 (h : Rules v units) : v a19 = false → v a240 = false → v a484 = false → v a930 = false → False := h (.end5False 0 2 7 9 10) (by decide)
theorem s29370 (h : Rules v units) : v a820 = true → v a700 = true → False := h (.joined44 1 6) (by decide)
theorem s29380 (h : Rules v units) : v a108 = true → v a220 = true → v a820 = false → False := h (.end4True 1 2 5 6) (by decide)
theorem s29383 (h : Rules v units) : v a119 = false → v a276 = false → v a700 = false → False := h (.end4False 1 3 4 6) (by decide)
theorem s29392 (h : Rules v units) : v a821 = true → v a701 = true → False := h (.joined44 1 7) (by decide)
theorem s29393 (h : Rules v units) : v a581 = true → v a941 = true → False := h (.joined35 1 7) (by decide)
theorem s29394 (h : Rules v units) : v a110 = true → v a581 = false → False := h (.end3True 1 2 7) (by decide)
theorem s29409 (h : Rules v units) : v a120 = true → v a287 = true → v a821 = false → False := h (.end4True 1 3 5 7) (by decide)
theorem s29416 (h : Rules v units) : v a132 = false → v a351 = false → v a701 = false → False := h (.end4False 1 4 6 7) (by decide)
theorem s29426 (h : Rules v units) : v a119 = false → v a276 = false → v a351 = false → v a941 = false → False := h (.end5False 1 3 4 6 7) (by decide)
theorem s29487 (h : Rules v units) : v a823 = true → v a703 = true → False := h (.joined44 1 9) (by decide)
theorem s29488 (h : Rules v units) : v a583 = true → v a943 = true → False := h (.joined35 1 9) (by decide)
theorem s29495 (h : Rules v units) : v a169 = true → v a583 = false → False := h (.end3True 1 8 9) (by decide)
theorem s29499 (h : Rules v units) : v a107 = false → v a213 = false → v a703 = false → False := h (.end4False 1 2 4 9) (by decide)
theorem s29501 (h : Rules v units) : v a108 = false → v a223 = false → v a703 = false → False := h (.end4False 1 2 5 9) (by decide)
theorem s29506 (h : Rules v units) : v a111 = true → v a247 = true → v a823 = false → False := h (.end4True 1 2 8 9) (by decide)
theorem s29511 (h : Rules v units) : v a120 = false → v a289 = false → v a703 = false → False := h (.end4False 1 3 5 9) (by decide)
theorem s29513 (h : Rules v units) : v a121 = false → v a298 = false → v a703 = false → False := h (.end4False 1 3 6 9) (by decide)
theorem s29536 (h : Rules v units) : v a161 = true → v a477 = true → v a823 = false → False := h (.end4True 1 7 8 9) (by decide)
theorem s29548 (h : Rules v units) : v a108 = false → v a221 = false → v a406 = false → v a943 = false → False := h (.end5False 1 2 5 7 9) (by decide)
theorem s29574 (h : Rules v units) : v a584 = true → v a944 = true → False := h (.joined35 1 10) (by decide)
theorem s29581 (h : Rules v units) : v a170 = true → v a584 = false → False := h (.end3True 1 8 10) (by decide)
theorem s29656 (h : Rules v units) : v a109 = false → v a232 = false → v a456 = false → v a944 = false → False := h (.end5False 1 2 6 9 10) (by decide)
theorem s29658 (h : Rules v units) : v a110 = false → v a240 = false → v a484 = false → v a944 = false → False := h (.end5False 1 2 7 9 10) (by decide)
theorem s29695 (h : Rules v units) : v a825 = true → v a705 = true → False := h (.joined44 1 11) (by decide)
theorem s29696 (h : Rules v units) : v a585 = true → v a945 = true → False := h (.joined35 1 11) (by decide)
theorem s29703 (h : Rules v units) : v a171 = true → v a585 = false → False := h (.end3True 1 8 11) (by decide)
theorem s29704 (h : Rules v units) : v a177 = true → v a585 = false → False := h (.end3True 1 9 11) (by decide)
theorem s29711 (h : Rules v units) : v a108 = false → v a225 = false → v a705 = false → False := h (.end4False 1 2 5 11) (by decide)
theorem s29721 (h : Rules v units) : v a113 = false → v a260 = false → v a705 = false → False := h (.end4False 1 2 10 11) (by decide)
theorem s29737 (h : Rules v units) : v a131 = false → v a346 = false → v a705 = false → False := h (.end4False 1 4 5 11) (by decide)
theorem s29766 (h : Rules v units) : v a161 = true → v a479 = true → v a825 = false → False := h (.end4True 1 7 8 11) (by decide)
theorem s29768 (h : Rules v units) : v a162 = true → v a485 = true → v a825 = false → False := h (.end4True 1 7 9 11) (by decide)
theorem s29799 (h : Rules v units) : v a109 = false → v a233 = false → v a462 = false → v a945 = false → False := h (.end5False 1 2 6 10 11) (by decide)
theorem s29862 (h : Rules v units) : v a826 = true → v a706 = true → False := h (.joined44 1 12) (by decide)
theorem s29877 (h : Rules v units) : v a107 = false → v a216 = false → v a706 = false → False := h (.end4False 1 2 4 12) (by decide)
theorem s29938 (h : Rules v units) : v a154 = true → v a458 = true → v a826 = false → False := h (.end4True 1 6 9 12) (by decide)
theorem s30085 (h : Rules v units) : v a587 = true → v a947 = true → False := h (.joined35 1 13) (by decide)
theorem s30092 (h : Rules v units) : v a173 = true → v a587 = false → False := h (.end3True 1 8 13) (by decide)
theorem s30235 (h : Rules v units) : v a109 = false → v a234 = false → v a468 = false → v a947 = false → False := h (.end5False 1 2 6 11 13) (by decide)
theorem s31206 (h : Rules v units) : v a833 = true → v a713 = true → False := h (.joined44 2 6) (by decide)
theorem s31212 (h : Rules v units) : v a197 = false → v a276 = false → v a713 = false → False := h (.end4False 2 3 4 6) (by decide)
theorem s31215 (h : Rules v units) : v a209 = true → v a341 = true → v a833 = false → False := h (.end4True 2 4 5 6) (by decide)
theorem s31219 (h : Rules v units) : v a594 = true → v a954 = true → False := h (.joined35 2 7) (by decide)
theorem s31222 (h : Rules v units) : v a221 = true → v a594 = false → False := h (.end3True 2 5 7) (by decide)
theorem s31237 (h : Rules v units) : v a197 = false → v a276 = false → v a351 = false → v a954 = false → False := h (.end5False 2 3 4 6 7) (by decide)
theorem s31277 (h : Rules v units) : v a836 = true → v a716 = true → False := h (.joined44 2 9) (by decide)
theorem s31278 (h : Rules v units) : v a596 = true → v a956 = true → False := h (.joined35 2 9) (by decide)
theorem s31284 (h : Rules v units) : v a247 = true → v a596 = false → False := h (.end3True 2 8 9) (by decide)
theorem s31286 (h : Rules v units) : v a197 = false → v a279 = false → v a716 = false → False := h (.end4False 2 3 4 9) (by decide)
theorem s31288 (h : Rules v units) : v a198 = false → v a289 = false → v a716 = false → False := h (.end4False 2 3 5 9) (by decide)
theorem s31296 (h : Rules v units) : v a209 = false → v a344 = false → v a716 = false → False := h (.end4False 2 4 5 9) (by decide)
theorem s31304 (h : Rules v units) : v a220 = false → v a398 = false → v a716 = false → False := h (.end4False 2 5 6 9) (by decide)
theorem s31313 (h : Rules v units) : v a239 = true → v a477 = true → v a836 = false → False := h (.end4True 2 7 8 9) (by decide)
theorem s31319 (h : Rules v units) : v a198 = false → v a286 = false → v a398 = false → v a956 = false → False := h (.end5False 2 3 5 6 9) (by decide)
theorem s31320 (h : Rules v units) : v a198 = false → v a287 = false → v a406 = false → v a956 = false → False := h (.end5False 2 3 5 7 9) (by decide)
theorem s31335 (h : Rules v units) : v a837 = true → v a717 = true → False := h (.joined44 2 10) (by decide)
theorem s31336 (h : Rules v units) : v a597 = true → v a957 = true → False := h (.joined35 2 10) (by decide)
theorem s31342 (h : Rules v units) : v a248 = true → v a597 = false → False := h (.end3True 2 8 10) (by decide)
theorem s31345 (h : Rules v units) : v a197 = false → v a280 = false → v a717 = false → False := h (.end4False 2 3 4 10) (by decide)
theorem s31347 (h : Rules v units) : v a198 = false → v a290 = false → v a717 = false → False := h (.end4False 2 3 5 10) (by decide)
theorem s31365 (h : Rules v units) : v a213 = false → v a375 = false → v a717 = false → False := h (.end4False 2 4 9 10) (by decide)
theorem s31380 (h : Rules v units) : v a239 = true → v a478 = true → v a837 = false → False := h (.end4True 2 7 8 10) (by decide)
theorem s31397 (h : Rules v units) : v a199 = false → v a298 = false → v a456 = false → v a957 = false → False := h (.end5False 2 3 6 9 10) (by decide)
theorem s31415 (h : Rules v units) : v a221 = false → v a406 = false → v a484 = false → v a957 = false → False := h (.end5False 2 5 7 9 10) (by decide)
theorem s31421 (h : Rules v units) : v a838 = true → v a718 = true → False := h (.joined44 2 11) (by decide)
theorem s31422 (h : Rules v units) : v a598 = true → v a958 = true → False := h (.joined35 2 11) (by decide)
theorem s31428 (h : Rules v units) : v a249 = true → v a598 = false → False := h (.end3True 2 8 11) (by decide)
theorem s31432 (h : Rules v units) : v a197 = false → v a281 = false → v a718 = false → False := h (.end4False 2 3 4 11) (by decide)
theorem s31434 (h : Rules v units) : v a198 = false → v a291 = false → v a718 = false → False := h (.end4False 2 3 5 11) (by decide)
theorem s31444 (h : Rules v units) : v a203 = false → v a326 = false → v a718 = false → False := h (.end4False 2 3 10 11) (by decide)
theorem s31446 (h : Rules v units) : v a209 = false → v a346 = false → v a718 = false → False := h (.end4False 2 4 5 11) (by decide)
theorem s31456 (h : Rules v units) : v a214 = false → v a381 = false → v a718 = false → False := h (.end4False 2 4 10 11) (by decide)
theorem s31466 (h : Rules v units) : v a224 = false → v a426 = false → v a718 = false → False := h (.end4False 2 5 10 11) (by decide)
theorem s31475 (h : Rules v units) : v a239 = true → v a479 = true → v a838 = false → False := h (.end4True 2 7 8 11) (by decide)
theorem s31477 (h : Rules v units) : v a240 = true → v a485 = true → v a838 = false → False := h (.end4True 2 7 9 11) (by decide)
theorem s31492 (h : Rules v units) : v a197 = false → v a280 = false → v a381 = false → v a958 = false → False := h (.end5False 2 3 4 10 11) (by decide)
theorem s31501 (h : Rules v units) : v a199 = false → v a299 = false → v a462 = false → v a958 = false → False := h (.end5False 2 3 6 10 11) (by decide)
theorem s31507 (h : Rules v units) : v a202 = false → v a320 = false → v a526 = false → v a958 = false → False := h (.end5False 2 3 9 10 11) (by decide)
theorem s31526 (h : Rules v units) : v a220 = false → v a399 = false → v a462 = false → v a958 = false → False := h (.end5False 2 5 6 10 11) (by decide)
theorem s31543 (h : Rules v units) : v a839 = true → v a719 = true → False := h (.joined44 2 12) (by decide)
theorem s31567 (h : Rules v units) : v a203 = false → v a327 = false → v a719 = false → False := h (.end4False 2 3 10 12) (by decide)
theorem s31569 (h : Rules v units) : v a204 = false → v a331 = false → v a719 = false → False := h (.end4False 2 3 11 12) (by decide)
theorem s31578 (h : Rules v units) : v a213 = true → v a377 = true → v a839 = false → False := h (.end4True 2 4 9 12) (by decide)
theorem s31579 (h : Rules v units) : v a213 = false → v a377 = false → v a719 = false → False := h (.end4False 2 4 9 12) (by decide)
theorem s31590 (h : Rules v units) : v a223 = true → v a422 = true → v a839 = false → False := h (.end4True 2 5 9 12) (by decide)
theorem s31600 (h : Rules v units) : v a232 = true → v a458 = true → v a839 = false → False := h (.end4True 2 6 9 12) (by decide)
theorem s31604 (h : Rules v units) : v a234 = true → v a467 = true → v a839 = false → False := h (.end4True 2 6 11 12) (by decide)
theorem s31610 (h : Rules v units) : v a241 = true → v a491 = true → v a839 = false → False := h (.end4True 2 7 10 12) (by decide)
theorem s31710 (h : Rules v units) : v a840 = true → v a720 = true → False := h (.joined44 2 13) (by decide)
theorem s31711 (h : Rules v units) : v a600 = true → v a960 = true → False := h (.joined35 2 13) (by decide)
theorem s31716 (h : Rules v units) : v a244 = true → v a600 = false → False := h (.end3True 2 7 13) (by decide)
theorem s31717 (h : Rules v units) : v a251 = true → v a600 = false → False := h (.end3True 2 8 13) (by decide)
theorem s31739 (h : Rules v units) : v a205 = false → v a335 = false → v a720 = false → False := h (.end4False 2 3 12 13) (by decide)
theorem s31753 (h : Rules v units) : v a215 = false → v a387 = false → v a720 = false → False := h (.end4False 2 4 11 13) (by decide)
theorem s31760 (h : Rules v units) : v a222 = true → v a417 = true → v a840 = false → False := h (.end4True 2 5 8 13) (by decide)
theorem s31762 (h : Rules v units) : v a223 = true → v a423 = true → v a840 = false → False := h (.end4True 2 5 9 13) (by decide)
theorem s31766 (h : Rules v units) : v a225 = true → v a432 = true → v a840 = false → False := h (.end4True 2 5 11 13) (by decide)
theorem s31776 (h : Rules v units) : v a233 = true → v a464 = true → v a840 = false → False := h (.end4True 2 6 10 13) (by decide)
theorem s31782 (h : Rules v units) : v a239 = true → v a481 = true → v a840 = false → False := h (.end4True 2 7 8 13) (by decide)
theorem s31786 (h : Rules v units) : v a241 = true → v a492 = true → v a840 = false → False := h (.end4True 2 7 10 13) (by decide)
theorem s31806 (h : Rules v units) : v a260 = true → v a542 = true → v a840 = false → False := h (.end4True 2 10 11 13) (by decide)
theorem s31831 (h : Rules v units) : v a199 = false → v a300 = false → v a468 = false → v a960 = false → False := h (.end5False 2 3 6 11 13) (by decide)
theorem s31870 (h : Rules v units) : v a213 = false → v a375 = false → v a528 = false → v a960 = false → False := h (.end5False 2 4 9 10 13) (by decide)
theorem s31872 (h : Rules v units) : v a213 = false → v a377 = false → v a535 = false → v a960 = false → False := h (.end5False 2 4 9 12 13) (by decide)
theorem s31880 (h : Rules v units) : v a220 = false → v a400 = false → v a468 = false → v a960 = false → False := h (.end5False 2 5 6 11 13) (by decide)
theorem s31933 (h : Rules v units) : v a601 = true → v a961 = true → False := h (.joined35 2 14) (by decide)
theorem s31938 (h : Rules v units) : v a245 = true → v a601 = false → False := h (.end3True 2 7 14) (by decide)
theorem s32129 (h : Rules v units) : v a213 = false → v a378 = false → v a538 = false → v a961 = false → False := h (.end5False 2 4 9 13 14) (by decide)
theorem s32726 (h : Rules v units) : v a850 = true → v a730 = true → False := h (.joined44 3 11) (by decide)
theorem s32746 (h : Rules v units) : v a280 = false → v a381 = false → v a730 = false → False := h (.end4False 3 4 10 11) (by decide)
theorem s32753 (h : Rules v units) : v a289 = true → v a421 = true → v a850 = false → False := h (.end4True 3 5 9 11) (by decide)
theorem s32764 (h : Rules v units) : v a299 = false → v a462 = false → v a730 = false → False := h (.end4False 3 6 10 11) (by decide)
theorem s32765 (h : Rules v units) : v a305 = true → v a479 = true → v a850 = false → False := h (.end4True 3 7 8 11) (by decide)
theorem s32934 (h : Rules v units) : v a852 = true → v a732 = true → False := h (.joined44 3 13) (by decide)
theorem s32953 (h : Rules v units) : v a279 = true → v a378 = true → v a852 = false → False := h (.end4True 3 4 9 13) (by decide)
theorem s32960 (h : Rules v units) : v a282 = false → v a390 = false → v a732 = false → False := h (.end4False 3 4 12 13) (by decide)
theorem s32965 (h : Rules v units) : v a288 = true → v a417 = true → v a852 = false → False := h (.end4True 3 5 8 13) (by decide)
theorem s32974 (h : Rules v units) : v a292 = false → v a435 = false → v a732 = false → False := h (.end4False 3 5 12 13) (by decide)
theorem s32979 (h : Rules v units) : v a298 = true → v a459 = true → v a852 = false → False := h (.end4True 3 6 9 13) (by decide)
theorem s32981 (h : Rules v units) : v a299 = true → v a464 = true → v a852 = false → False := h (.end4True 3 6 10 13) (by decide)
theorem s32984 (h : Rules v units) : v a300 = false → v a468 = false → v a732 = false → False := h (.end4False 3 6 11 13) (by decide)
theorem s33656 (h : Rules v units) : v a860 = true → v a740 = true → False := h (.joined44 4 10) (by decide)
theorem s33670 (h : Rules v units) : v a344 = false → v a420 = false → v a740 = false → False := h (.end4False 4 5 9 10) (by decide)
theorem s33673 (h : Rules v units) : v a352 = true → v a450 = true → v a860 = false → False := h (.end4True 4 6 8 10) (by decide)
theorem s33677 (h : Rules v units) : v a360 = true → v a478 = true → v a860 = false → False := h (.end4True 4 7 8 10) (by decide)
theorem s33693 (h : Rules v units) : v a861 = true → v a741 = true → False := h (.joined44 4 11) (by decide)
theorem s33710 (h : Rules v units) : v a345 = false → v a426 = false → v a741 = false → False := h (.end4False 4 5 10 11) (by decide)
theorem s33721 (h : Rules v units) : v a361 = true → v a485 = true → v a861 = false → False := h (.end4True 4 7 9 11) (by decide)
theorem s33751 (h : Rules v units) : v a862 = true → v a742 = true → False := h (.joined44 4 12) (by decide)
theorem s33767 (h : Rules v units) : v a344 = false → v a422 = false → v a742 = false → False := h (.end4False 4 5 9 12) (by decide)
theorem s33771 (h : Rules v units) : v a346 = false → v a431 = false → v a742 = false → False := h (.end4False 4 5 11 12) (by decide)
theorem s33778 (h : Rules v units) : v a354 = true → v a463 = true → v a862 = false → False := h (.end4True 4 6 10 12) (by decide)
theorem s33782 (h : Rules v units) : v a360 = true → v a480 = true → v a862 = false → False := h (.end4True 4 7 8 12) (by decide)
theorem s33837 (h : Rules v units) : v a863 = true → v a743 = true → False := h (.joined44 4 13) (by decide)
theorem s33838 (h : Rules v units) : v a623 = true → v a983 = true → False := h (.joined35 4 13) (by decide)
theorem s33840 (h : Rules v units) : v a357 = true → v a623 = false → False := h (.end3True 4 6 13) (by decide)
theorem s33841 (h : Rules v units) : v a365 = true → v a623 = false → False := h (.end3True 4 7 13) (by decide)
theorem s33856 (h : Rules v units) : v a345 = false → v a428 = false → v a743 = false → False := h (.end4False 4 5 10 13) (by decide)
theorem s33858 (h : Rules v units) : v a346 = false → v a432 = false → v a743 = false → False := h (.end4False 4 5 11 13) (by decide)
theorem s33860 (h : Rules v units) : v a347 = false → v a435 = false → v a743 = false → False := h (.end4False 4 5 12 13) (by decide)
theorem s33863 (h : Rules v units) : v a352 = true → v a453 = true → v a863 = false → False := h (.end4True 4 6 8 13) (by decide)
theorem s33873 (h : Rules v units) : v a360 = true → v a481 = true → v a863 = false → False := h (.end4True 4 7 8 13) (by decide)
theorem s33898 (h : Rules v units) : v a381 = false → v a542 = false → v a743 = false → False := h (.end4False 4 10 11 13) (by decide)
theorem s33900 (h : Rules v units) : v a382 = false → v a545 = false → v a743 = false → False := h (.end4False 4 10 12 13) (by decide)
theorem s33902 (h : Rules v units) : v a386 = false → v a551 = false → v a743 = false → False := h (.end4False 4 11 12 13) (by decide)
theorem s33918 (h : Rules v units) : v a344 = false → v a420 = false → v a528 = false → v a983 = false → False := h (.end5False 4 5 9 10 13) (by decide)
theorem s33920 (h : Rules v units) : v a344 = false → v a422 = false → v a535 = false → v a983 = false → False := h (.end5False 4 5 9 12 13) (by decide)
theorem s33923 (h : Rules v units) : v a346 = false → v a431 = false → v a551 = false → v a983 = false → False := h (.end5False 4 5 11 12 13) (by decide)
theorem s33959 (h : Rules v units) : v a864 = true → v a744 = true → False := h (.joined44 4 14) (by decide)
theorem s33960 (h : Rules v units) : v a624 = true → v a984 = true → False := h (.joined35 4 14) (by decide)
theorem s33963 (h : Rules v units) : v a366 = true → v a624 = false → False := h (.end3True 4 7 14) (by decide)
theorem s33992 (h : Rules v units) : v a354 = true → v a465 = true → v a864 = false → False := h (.end4True 4 6 10 14) (by decide)
theorem s34027 (h : Rules v units) : v a377 = false → v a536 = false → v a744 = false → False := h (.end4False 4 9 12 14) (by decide)
theorem s34063 (h : Rules v units) : v a344 = false → v a423 = false → v a538 = false → v a984 = false → False := h (.end5False 4 5 9 13 14) (by decide)
theorem s34371 (h : Rules v units) : v a870 = true → v a750 = true → False := h (.joined44 5 10) (by decide)
theorem s34382 (h : Rules v units) : v a398 = false → v a456 = false → v a750 = false → False := h (.end4False 5 6 9 10) (by decide)
theorem s34383 (h : Rules v units) : v a405 = true → v a478 = true → v a870 = false → False := h (.end4True 5 7 8 10) (by decide)
theorem s34393 (h : Rules v units) : v a871 = true → v a751 = true → False := h (.joined44 5 11) (by decide)
theorem s34407 (h : Rules v units) : v a399 = false → v a462 = false → v a751 = false → False := h (.end4False 5 6 10 11) (by decide)
theorem s34408 (h : Rules v units) : v a405 = true → v a479 = true → v a871 = false → False := h (.end4True 5 7 8 11) (by decide)
theorem s34410 (h : Rules v units) : v a406 = true → v a485 = true → v a871 = false → False := h (.end4True 5 7 9 11) (by decide)
theorem s34488 (h : Rules v units) : v a873 = true → v a753 = true → False := h (.joined44 5 13) (by decide)
theorem s34489 (h : Rules v units) : v a633 = true → v a993 = true → False := h (.joined35 5 13) (by decide)
theorem s34491 (h : Rules v units) : v a410 = true → v a633 = false → False := h (.end3True 5 7 13) (by decide)
theorem s34499 (h : Rules v units) : v a397 = true → v a453 = true → v a873 = false → False := h (.end4True 5 6 8 13) (by decide)
theorem s34506 (h : Rules v units) : v a400 = false → v a468 = false → v a753 = false → False := h (.end4False 5 6 11 13) (by decide)
theorem s34509 (h : Rules v units) : v a405 = true → v a481 = true → v a873 = false → False := h (.end4True 5 7 8 13) (by decide)
theorem s34536 (h : Rules v units) : v a427 = false → v a545 = false → v a753 = false → False := h (.end4False 5 10 12 13) (by decide)
theorem s34538 (h : Rules v units) : v a431 = false → v a551 = false → v a753 = false → False := h (.end4False 5 11 12 13) (by decide)
theorem s34545 (h : Rules v units) : v a397 = false → v a450 = false → v a513 = false → v a993 = false → False := h (.end5False 5 6 8 10 13) (by decide)
theorem s34550 (h : Rules v units) : v a398 = false → v a458 = false → v a535 = false → v a993 = false → False := h (.end5False 5 6 9 12 13) (by decide)
theorem s34575 (h : Rules v units) : v a634 = true → v a994 = true → False := h (.joined35 5 14) (by decide)
theorem s34577 (h : Rules v units) : v a411 = true → v a634 = false → False := h (.end3True 5 7 14) (by decide)
theorem s34650 (h : Rules v units) : v a397 = false → v a453 = false → v a523 = false → v a994 = false → False := h (.end5False 5 6 8 13 14) (by decide)
theorem s34654 (h : Rules v units) : v a398 = false → v a459 = false → v a538 = false → v a994 = false → False := h (.end5False 5 6 9 13 14) (by decide)
theorem s34697 (h : Rules v units) : v a635 = true → v a995 = true → False := h (.joined35 5 15) (by decide)
theorem s34699 (h : Rules v units) : v a412 = true → v a635 = false → False := h (.end3True 5 7 15) (by decide)
theorem s34790 (h : Rules v units) : v a397 = false → v a453 = false → v a524 = false → v a995 = false → False := h (.end5False 5 6 8 13 15) (by decide)
theorem s34842 (h : Rules v units) : v a417 = false → v a523 = false → v a560 = false → v a995 = false → False := h (.end5False 5 8 13 14 15) (by decide)
theorem s34945 (h : Rules v units) : v a882 = true → v a762 = true → False := h (.joined44 6 13) (by decide)
theorem s34946 (h : Rules v units) : v a642 = true → v a1002 = true → False := h (.joined35 6 13) (by decide)
theorem s34947 (h : Rules v units) : v a446 = true → v a642 = false → False := h (.end3True 6 7 13) (by decide)
theorem s34953 (h : Rules v units) : v a441 = true → v a481 = true → v a882 = false → False := h (.end4True 6 7 8 13) (by decide)
theorem s34972 (h : Rules v units) : v a456 = false → v a528 = false → v a762 = false → False := h (.end4False 6 9 10 13) (by decide)
theorem s34976 (h : Rules v units) : v a458 = false → v a535 = false → v a762 = false → False := h (.end4False 6 9 12 13) (by decide)
theorem s34978 (h : Rules v units) : v a462 = false → v a542 = false → v a762 = false → False := h (.end4False 6 10 11 13) (by decide)
theorem s34980 (h : Rules v units) : v a463 = false → v a545 = false → v a762 = false → False := h (.end4False 6 10 12 13) (by decide)
theorem s34982 (h : Rules v units) : v a467 = false → v a551 = false → v a762 = false → False := h (.end4False 6 11 12 13) (by decide)
theorem s34997 (h : Rules v units) : v a450 = false → v a512 = false → v a545 = false → v a1002 = false → False := h (.end5False 6 8 10 12 13) (by decide)
theorem s35000 (h : Rules v units) : v a456 = false → v a527 = false → v a545 = false → v a1002 = false → False := h (.end5False 6 9 10 12 13) (by decide)
theorem s35003 (h : Rules v units) : v a883 = true → v a763 = true → False := h (.joined44 6 14) (by decide)
theorem s35004 (h : Rules v units) : v a643 = true → v a1003 = true → False := h (.joined35 6 14) (by decide)
theorem s35005 (h : Rules v units) : v a447 = true → v a643 = false → False := h (.end3True 6 7 14) (by decide)
theorem s35012 (h : Rules v units) : v a441 = true → v a482 = true → v a883 = false → False := h (.end4True 6 7 8 14) (by decide)
theorem s35022 (h : Rules v units) : v a446 = true → v a502 = true → v a883 = false → False := h (.end4True 6 7 13 14) (by decide)
theorem s35027 (h : Rules v units) : v a450 = false → v a514 = false → v a763 = false → False := h (.end4False 6 8 10 14) (by decide)
theorem s35039 (h : Rules v units) : v a458 = false → v a536 = false → v a763 = false → False := h (.end4False 6 9 12 14) (by decide)
theorem s35045 (h : Rules v units) : v a463 = false → v a546 = false → v a763 = false → False := h (.end4False 6 10 12 14) (by decide)
theorem s35047 (h : Rules v units) : v a464 = false → v a548 = false → v a763 = false → False := h (.end4False 6 10 13 14) (by decide)
theorem s35075 (h : Rules v units) : v a450 = false → v a513 = false → v a548 = false → v a1003 = false → False := h (.end5False 6 8 10 13 14) (by decide)
theorem s35089 (h : Rules v units) : v a884 = true → v a764 = true → False := h (.joined44 6 15) (by decide)
theorem s35090 (h : Rules v units) : v a644 = true → v a1004 = true → False := h (.joined35 6 15) (by decide)
theorem s35091 (h : Rules v units) : v a448 = true → v a644 = false → False := h (.end3True 6 7 15) (by decide)
theorem s35109 (h : Rules v units) : v a446 = true → v a503 = true → v a884 = false → False := h (.end4True 6 7 13 15) (by decide)
theorem s35142 (h : Rules v units) : v a465 = false → v a550 = false → v a764 = false → False := h (.end4False 6 10 14 15) (by decide)
theorem s35183 (h : Rules v units) : v a450 = false → v a513 = false → v a549 = false → v a1004 = false → False := h (.end5False 6 8 10 13 15) (by decide)
theorem s35190 (h : Rules v units) : v a453 = false → v a523 = false → v a560 = false → v a1004 = false → False := h (.end5False 6 8 13 14 15) (by decide)
theorem s35352 (h : Rules v units) : v a652 = true → v a1012 = true → False := h (.joined35 7 15) (by decide)
theorem s35353 (h : Rules v units) : v a483 = true → v a652 = false → False := h (.end3True 7 8 15) (by decide)
theorem s35358 (h : Rules v units) : v a503 = true → v a652 = false → False := h (.end3True 7 13 15) (by decide)
theorem s35431 (h : Rules v units) : v a491 = false → v a546 = false → v a559 = false → v a1012 = false → False := h (.end5False 7 10 12 14 15) (by decide)
theorem s35432 (h : Rules v units) : v a492 = false → v a548 = false → v a560 = false → v a1012 = false → False := h (.end5False 7 10 13 14 15) (by decide)
theorem s35448 (h : Rules v units) : v a896 = true → v a776 = true → False := h (.joined44 8 12) (by decide)
theorem s35456 (h : Rules v units) : v a506 = false → v a531 = false → v a776 = false → False := h (.end4False 8 9 11 12) (by decide)
theorem s35457 (h : Rules v units) : v a511 = true → v a541 = true → v a896 = false → False := h (.end4True 8 10 11 12) (by decide)
theorem s35461 (h : Rules v units) : v a657 = true → v a1017 = true → False := h (.joined35 8 13) (by decide)
theorem s35463 (h : Rules v units) : v a513 = true → v a657 = false → False := h (.end3True 8 10 13) (by decide)
theorem s35480 (h : Rules v units) : v a506 = false → v a531 = false → v a551 = false → v a1017 = false → False := h (.end5False 8 9 11 12 13) (by decide)
theorem s35482 (h : Rules v units) : v a898 = true → v a778 = true → False := h (.joined44 8 14) (by decide)
theorem s35483 (h : Rules v units) : v a658 = true → v a1018 = true → False := h (.joined35 8 14) (by decide)
theorem s35488 (h : Rules v units) : v a523 = true → v a658 = false → False := h (.end3True 8 13 14) (by decide)
theorem s35492 (h : Rules v units) : v a506 = false → v a533 = false → v a778 = false → False := h (.end4False 8 9 11 14) (by decide)
theorem s35499 (h : Rules v units) : v a512 = true → v a546 = true → v a898 = false → False := h (.end4True 8 10 12 14) (by decide)
theorem s35512 (h : Rules v units) : v a506 = false → v a531 = false → v a552 = false → v a1018 = false → False := h (.end5False 8 9 11 12 14) (by decide)
theorem s35519 (h : Rules v units) : v a899 = true → v a779 = true → False := h (.joined44 8 15) (by decide)
theorem s35520 (h : Rules v units) : v a659 = true → v a1019 = true → False := h (.joined35 8 15) (by decide)
theorem s35525 (h : Rules v units) : v a524 = true → v a659 = false → False := h (.end3True 8 13 15) (by decide)
theorem s35526 (h : Rules v units) : v a525 = true → v a659 = false → False := h (.end3True 8 14 15) (by decide)
theorem s35530 (h : Rules v units) : v a506 = false → v a534 = false → v a779 = false → False := h (.end4False 8 9 11 15) (by decide)
theorem s35543 (h : Rules v units) : v a514 = true → v a550 = true → v a899 = false → False := h (.end4True 8 10 14 15) (by decide)
theorem s35555 (h : Rules v units) : v a523 = true → v a560 = true → v a899 = false → False := h (.end4True 8 13 14 15) (by decide)
theorem s35561 (h : Rules v units) : v a506 = false → v a531 = false → v a553 = false → v a1019 = false → False := h (.end5False 8 9 11 12 15) (by decide)
theorem s35565 (h : Rules v units) : v a507 = false → v a536 = false → v a559 = false → v a1019 = false → False := h (.end5False 8 9 12 14 15) (by decide)
theorem s35571 (h : Rules v units) : v a512 = false → v a546 = false → v a559 = false → v a1019 = false → False := h (.end5False 8 10 12 14 15) (by decide)
theorem s35600 (h : Rules v units) : v a904 = true → v a784 = true → False := h (.joined44 9 14) (by decide)
theorem s35610 (h : Rules v units) : v a528 = true → v a548 = true → v a904 = false → False := h (.end4True 9 10 13 14) (by decide)
theorem s35613 (h : Rules v units) : v a531 = false → v a552 = false → v a784 = false → False := h (.end4False 9 11 12 14) (by decide)
theorem s35622 (h : Rules v units) : v a905 = true → v a785 = true → False := h (.joined44 9 15) (by decide)
theorem s35633 (h : Rules v units) : v a528 = true → v a549 = true → v a905 = false → False := h (.end4True 9 10 13 15) (by decide)
theorem s35638 (h : Rules v units) : v a531 = false → v a553 = false → v a785 = false → False := h (.end4False 9 11 12 15) (by decide)
theorem s35646 (h : Rules v units) : v a536 = false → v a559 = false → v a785 = false → False := h (.end4False 9 12 14 15) (by decide)
theorem s35647 (h : Rules v units) : v a538 = true → v a560 = true → v a905 = false → False := h (.end4True 9 13 14 15) (by decide)
theorem s35745 (h : Rules v units) : v a441 = false → False := h (.unit 6 7 8 true) (by decide)
theorem s35746 (h : Rules v units) : v a477 = false → False := h (.unit 7 8 9 true) (by decide)
theorem s35749 (h : Rules v units) : v a197 = true → False := h (.unit 2 3 4 false) (by decide)
theorem s35750 (h : Rules v units) : v a551 = true → False := h (.unit 11 12 13 false) (by decide)
theorem s35751 (h : Rules v units) : v a352 = false → False := h (.unit 4 6 8 true) (by decide)
theorem s35752 (h : Rules v units) : v a485 = false → False := h (.unit 7 9 11 true) (by decide)
theorem p0 (h : Rules v units) : v a505 = true → False := by
  intro x0
  have t0 : v a477 = true := force (fun z => s35746 h z)
  have t1 : v a441 = true := force (fun z => s35745 h z)
  exact s18677 h t1 t0 x0
theorem p1 (h : Rules v units) : v a506 = true → False := by
  intro x0
  have t0 : v a477 = true := force (fun z => s35746 h z)
  have t1 : v a441 = true := force (fun z => s35745 h z)
  exact s18678 h t1 t0 x0
theorem p2 (h : Rules v units) : v a507 = true → False := by
  intro x0
  have t0 : v a477 = true := force (fun z => s35746 h z)
  have t1 : v a441 = true := force (fun z => s35745 h z)
  exact s18679 h t1 t0 x0
theorem p3 (h : Rules v units) : v a442 = false → False := by
  intro x0
  have t0 : v a477 = true := force (fun z => s35746 h z)
  have t1 : v a441 = true := force (fun z => s35745 h z)
  exact s12884 h t1 x0 t0
theorem p4 (h : Rules v units) : v a449 = false → False := by
  intro x0
  have t0 : v a477 = true := force (fun z => s35746 h z)
  have t1 : v a441 = true := force (fun z => s35745 h z)
  exact s12886 h t1 x0 t0
theorem p5 (h : Rules v units) : v a296 = true → False := by
  intro x0
  have t0 : v a477 = true := force (fun z => s35746 h z)
  have t1 : v a441 = true := force (fun z => s35745 h z)
  exact s17927 h x0 t1 t0
theorem p6 (h : Rules v units) : v a351 = true → False := by
  intro x0
  have t0 : v a477 = true := force (fun z => s35746 h z)
  have t1 : v a441 = true := force (fun z => s35745 h z)
  exact s18257 h x0 t1 t0
theorem p7 (h : Rules v units) : v a396 = true → False := by
  intro x0
  have t0 : v a477 = true := force (fun z => s35746 h z)
  have t1 : v a441 = true := force (fun z => s35745 h z)
  exact s18467 h x0 t1 t0
theorem p8 (h : Rules v units) : v a360 = false → False := by
  intro x0
  have t0 : v a352 = true := force (fun z => s35751 h z)
  have t1 : v a351 = false := force (fun z => p6 h z)
  exact s10961 h t1 t0 x0
theorem p9 (h : Rules v units) : v a353 = false → False := by
  intro x0
  have t0 : v a352 = true := force (fun z => s35751 h z)
  have t1 : v a449 = true := force (fun z => p4 h z)
  exact s11028 h t0 x0 t1
theorem p10 (h : Rules v units) : v a368 = false → False := by
  intro x0
  have t0 : v a352 = true := force (fun z => s35751 h z)
  have t1 : v a449 = true := force (fun z => p4 h z)
  exact s11030 h t0 x0 t1
theorem p11 (h : Rules v units) : v a41 = true → False := by
  intro x0
  have t0 : v a352 = true := force (fun z => s35751 h z)
  have t1 : v a449 = true := force (fun z => p4 h z)
  exact s15484 h x0 t0 t1
theorem p12 (h : Rules v units) : v a132 = true → False := by
  intro x0
  have t0 : v a352 = true := force (fun z => s35751 h z)
  have t1 : v a449 = true := force (fun z => p4 h z)
  exact s16485 h x0 t0 t1
theorem p13 (h : Rules v units) : v a210 = true → False := by
  intro x0
  have t0 : v a352 = true := force (fun z => s35751 h z)
  have t1 : v a449 = true := force (fun z => p4 h z)
  exact s17200 h x0 t0 t1
theorem p14 (h : Rules v units) : v a276 = true → False := by
  intro x0
  have t0 : v a352 = true := force (fun z => s35751 h z)
  have t1 : v a449 = true := force (fun z => p4 h z)
  exact s17695 h x0 t0 t1
theorem p15 (h : Rules v units) : v a361 = false → False := by
  intro x0
  have t0 : v a360 = true := force (fun z => p8 h z)
  have t1 : v a368 = true := force (fun z => p10 h z)
  exact s11250 h t0 x0 t1
theorem p16 (h : Rules v units) : v a42 = true → False := by
  intro x0
  have t0 : v a360 = true := force (fun z => p8 h z)
  have t1 : v a477 = true := force (fun z => s35746 h z)
  exact s15512 h x0 t0 t1
theorem p17 (h : Rules v units) : v a211 = true → False := by
  intro x0
  have t0 : v a360 = true := force (fun z => p8 h z)
  have t1 : v a477 = true := force (fun z => s35746 h z)
  exact s17228 h x0 t0 t1
theorem p18 (h : Rules v units) : v a277 = true → False := by
  intro x0
  have t0 : v a360 = true := force (fun z => p8 h z)
  have t1 : v a477 = true := force (fun z => s35746 h z)
  exact s17723 h x0 t0 t1
theorem p19 (h : Rules v units) : v a687 = false → False := by
  intro x0
  have t0 : v a41 = false := force (fun z => p11 h z)
  have t1 : v a351 = false := force (fun z => p6 h z)
  exact s27054 h t0 t1 x0
theorem p20 (h : Rules v units) : v a701 = false → False := by
  intro x0
  have t0 : v a132 = false := force (fun z => p12 h z)
  have t1 : v a351 = false := force (fun z => p6 h z)
  exact s29416 h t0 t1 x0
theorem p21 (h : Rules v units) : v a199 = true → False := by
  intro x0
  have t0 : v a210 = false := force (fun z => p13 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  exact s6561 h t1 x0 t0
theorem p22 (h : Rules v units) : v a446 = false → False := by
  intro x0
  have t0 : v a276 = false := force (fun z => p14 h z)
  have t1 : v a351 = false := force (fun z => p6 h z)
  have t2 : v a197 = false := force (fun z => s35749 h z)
  exact s23984 h t2 t0 t1 x0
theorem p23 (h : Rules v units) : v a447 = false → False := by
  intro x0
  have t0 : v a276 = false := force (fun z => p14 h z)
  have t1 : v a351 = false := force (fun z => p6 h z)
  have t2 : v a197 = false := force (fun z => s35749 h z)
  exact s23985 h t2 t0 t1 x0
theorem p24 (h : Rules v units) : v a448 = false → False := by
  intro x0
  have t0 : v a276 = false := force (fun z => p14 h z)
  have t1 : v a351 = false := force (fun z => p6 h z)
  have t2 : v a197 = false := force (fun z => s35749 h z)
  exact s23986 h t2 t0 t1 x0
theorem p25 (h : Rules v units) : v a713 = false → False := by
  intro x0
  have t0 : v a276 = false := force (fun z => p14 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  exact s31212 h t1 t0 x0
theorem p26 (h : Rules v units) : v a954 = false → False := by
  intro x0
  have t0 : v a276 = false := force (fun z => p14 h z)
  have t1 : v a351 = false := force (fun z => p6 h z)
  have t2 : v a197 = false := force (fun z => s35749 h z)
  exact s31237 h t2 t0 t1 x0
theorem p27 (h : Rules v units) : v a15 = false → False := by
  intro x0
  have t0 : v a276 = false := force (fun z => p14 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  have t2 : v a351 = false := force (fun z => p6 h z)
  exact s19940 h x0 t1 t0 t2
theorem p28 (h : Rules v units) : v a106 = false → False := by
  intro x0
  have t0 : v a276 = false := force (fun z => p14 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  have t2 : v a351 = false := force (fun z => p6 h z)
  exact s21942 h x0 t1 t0 t2
theorem p29 (h : Rules v units) : v a200 = true → False := by
  intro x0
  have t0 : v a211 = false := force (fun z => p17 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  exact s6569 h t1 x0 t0
theorem p30 (h : Rules v units) : v a807 = true → False := by
  intro x0
  have t0 : v a687 = true := force (fun z => p19 h z)
  exact s27019 h x0 t0
theorem p31 (h : Rules v units) : v a821 = true → False := by
  intro x0
  have t0 : v a701 = true := force (fun z => p20 h z)
  exact s29392 h x0 t0
theorem p32 (h : Rules v units) : v a642 = false → False := by
  intro x0
  have t0 : v a446 = true := force (fun z => p22 h z)
  exact s34947 h t0 x0
theorem p33 (h : Rules v units) : v a643 = false → False := by
  intro x0
  have t0 : v a447 = true := force (fun z => p23 h z)
  exact s35005 h t0 x0
theorem p34 (h : Rules v units) : v a644 = false → False := by
  intro x0
  have t0 : v a448 = true := force (fun z => p24 h z)
  exact s35091 h t0 x0
theorem p35 (h : Rules v units) : v a833 = true → False := by
  intro x0
  have t0 : v a713 = true := force (fun z => p25 h z)
  exact s31206 h x0 t0
theorem p36 (h : Rules v units) : v a594 = true → False := by
  intro x0
  have t0 : v a954 = true := force (fun z => p26 h z)
  exact s31219 h x0 t0
theorem p37 (h : Rules v units) : v a1002 = true → False := by
  intro x0
  have t0 : v a642 = true := force (fun z => p32 h z)
  exact s34946 h t0 x0
theorem p38 (h : Rules v units) : v a1003 = true → False := by
  intro x0
  have t0 : v a643 = true := force (fun z => p33 h z)
  exact s35004 h t0 x0
theorem p39 (h : Rules v units) : v a1004 = true → False := by
  intro x0
  have t0 : v a644 = true := force (fun z => p34 h z)
  exact s35090 h t0 x0
theorem p40 (h : Rules v units) : v a221 = true → False := by
  intro x0
  have t0 : v a594 = false := force (fun z => p36 h z)
  exact s31222 h x0 t0
theorem p41 (h : Rules v units) : v a479 = false → False := by
  intro x0
  have t0 : v a485 = true := force (fun z => s35752 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  exact s13567 h x0 t0 t1
theorem p42 (h : Rules v units) : v a531 = true → False := by
  intro x0
  have t0 : v a485 = true := force (fun z => s35752 h z)
  have t1 : v a361 = true := force (fun z => p15 h z)
  exact s18367 h t1 t0 x0
theorem p43 (h : Rules v units) : v a532 = true → False := by
  intro x0
  have t0 : v a485 = true := force (fun z => s35752 h z)
  have t1 : v a361 = true := force (fun z => p15 h z)
  exact s18368 h t1 t0 x0
theorem p44 (h : Rules v units) : v a533 = true → False := by
  intro x0
  have t0 : v a485 = true := force (fun z => s35752 h z)
  have t1 : v a361 = true := force (fun z => p15 h z)
  exact s18369 h t1 t0 x0
theorem p45 (h : Rules v units) : v a534 = true → False := by
  intro x0
  have t0 : v a485 = true := force (fun z => s35752 h z)
  have t1 : v a361 = true := force (fun z => p15 h z)
  exact s18370 h t1 t0 x0
theorem p46 (h : Rules v units) : v a861 = false → False := by
  intro x0
  have t0 : v a485 = true := force (fun z => s35752 h z)
  have t1 : v a361 = true := force (fun z => p15 h z)
  exact s33721 h t1 t0 x0
theorem p47 (h : Rules v units) : v a457 = false → False := by
  intro x0
  have t0 : v a485 = true := force (fun z => s35752 h z)
  have t1 : v a442 = true := force (fun z => p3 h z)
  exact s12950 h t1 x0 t0
theorem p48 (h : Rules v units) : v a376 = false → False := by
  intro x0
  have t0 : v a485 = true := force (fun z => s35752 h z)
  have t1 : v a361 = true := force (fun z => p15 h z)
  exact s11318 h t1 x0 t0
theorem p49 (h : Rules v units) : v a516 = true → False := by
  intro x0
  have t0 : v a479 = true := force (fun z => p41 h z)
  have t1 : v a360 = true := force (fun z => p8 h z)
  exact s18352 h t1 t0 x0
theorem p50 (h : Rules v units) : v a535 = true → False := by
  intro x0
  have t0 : v a531 = false := force (fun z => p42 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s14365 h t0 x0 t1
theorem p51 (h : Rules v units) : v a557 = false → False := by
  intro x0
  have t0 : v a531 = false := force (fun z => p42 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  have t2 : v a551 = false := force (fun z => s35750 h z)
  exact s26919 h t1 t0 t2 x0
theorem p52 (h : Rules v units) : v a776 = false → False := by
  intro x0
  have t0 : v a531 = false := force (fun z => p42 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  exact s35456 h t1 t0 x0
theorem p53 (h : Rules v units) : v a1017 = false → False := by
  intro x0
  have t0 : v a531 = false := force (fun z => p42 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  have t2 : v a551 = false := force (fun z => s35750 h z)
  exact s35480 h t1 t0 t2 x0
theorem p54 (h : Rules v units) : v a78 = false → False := by
  intro x0
  have t0 : v a531 = false := force (fun z => p42 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  have t2 : v a551 = false := force (fun z => s35750 h z)
  exact s21886 h x0 t1 t0 t2
theorem p55 (h : Rules v units) : v a169 = false → False := by
  intro x0
  have t0 : v a531 = false := force (fun z => p42 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  have t2 : v a551 = false := force (fun z => s35750 h z)
  exact s23888 h x0 t1 t0 t2
theorem p56 (h : Rules v units) : v a247 = false → False := by
  intro x0
  have t0 : v a531 = false := force (fun z => p42 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  have t2 : v a551 = false := force (fun z => s35750 h z)
  exact s25175 h x0 t1 t0 t2
theorem p57 (h : Rules v units) : v a413 = false → False := by
  intro x0
  have t0 : v a531 = false := force (fun z => p42 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  have t2 : v a551 = false := force (fun z => s35750 h z)
  exact s26681 h x0 t1 t0 t2
theorem p58 (h : Rules v units) : v a778 = false → False := by
  intro x0
  have t0 : v a533 = false := force (fun z => p44 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  exact s35492 h t1 t0 x0
theorem p59 (h : Rules v units) : v a779 = false → False := by
  intro x0
  have t0 : v a534 = false := force (fun z => p45 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  exact s35530 h t1 t0 x0
theorem p60 (h : Rules v units) : v a741 = true → False := by
  intro x0
  have t0 : v a861 = true := force (fun z => p46 h z)
  exact s33693 h t0 x0
theorem p61 (h : Rules v units) : v a355 = false → False := by
  intro x0
  have t0 : v a457 = true := force (fun z => p47 h z)
  have t1 : v a353 = true := force (fun z => p9 h z)
  exact s11092 h t1 x0 t0
theorem p62 (h : Rules v units) : v a520 = true → False := by
  intro x0
  have t0 : v a516 = false := force (fun z => p49 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s14205 h t0 x0 t1
theorem p63 (h : Rules v units) : v a896 = true → False := by
  intro x0
  have t0 : v a776 = true := force (fun z => p52 h z)
  exact s35448 h x0 t0
theorem p64 (h : Rules v units) : v a657 = true → False := by
  intro x0
  have t0 : v a1017 = true := force (fun z => p53 h z)
  exact s35461 h x0 t0
theorem p65 (h : Rules v units) : v a569 = false → False := by
  intro x0
  have t0 : v a78 = true := force (fun z => p54 h z)
  exact s27172 h t0 x0
theorem p66 (h : Rules v units) : v a583 = false → False := by
  intro x0
  have t0 : v a169 = true := force (fun z => p55 h z)
  exact s29495 h t0 x0
theorem p67 (h : Rules v units) : v a596 = false → False := by
  intro x0
  have t0 : v a247 = true := force (fun z => p56 h z)
  exact s31284 h t0 x0
theorem p68 (h : Rules v units) : v a898 = true → False := by
  intro x0
  have t0 : v a778 = true := force (fun z => p58 h z)
  exact s35482 h x0 t0
theorem p69 (h : Rules v units) : v a899 = true → False := by
  intro x0
  have t0 : v a779 = true := force (fun z => p59 h z)
  exact s35519 h x0 t0
theorem p70 (h : Rules v units) : v a513 = true → False := by
  intro x0
  have t0 : v a657 = false := force (fun z => p64 h z)
  exact s35463 h x0 t0
theorem p71 (h : Rules v units) : v a929 = true → False := by
  intro x0
  have t0 : v a569 = true := force (fun z => p65 h z)
  exact s27164 h t0 x0
theorem p72 (h : Rules v units) : v a943 = true → False := by
  intro x0
  have t0 : v a583 = true := force (fun z => p66 h z)
  exact s29488 h t0 x0
theorem p73 (h : Rules v units) : v a956 = true → False := by
  intro x0
  have t0 : v a596 = true := force (fun z => p67 h z)
  exact s31278 h t0 x0
theorem p74 (h : Rules v units) : v a481 = true → v a463 = false → v a341 = true → v a405 = true → False := by
  intro x0 x1 x2 x3
  have t0 : v a441 = true := force (fun z => s35745 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  have t2 : v a557 = true := force (fun z => p51 h z)
  have t3 : v a532 = false := force (fun z => p43 h z)
  have t4 : v a506 = false := force (fun z => p1 h z)
  have t5 : v a355 = true := force (fun z => p61 h z)
  have t6 : v a882 = true := force (fun z => s34953 h t0 x0 z)
  have t7 : v a873 = true := force (fun z => s34509 h x3 x0 z)
  have t8 : v a762 = false := force (fun z => s34945 h t6 z)
  have t9 : v a753 = false := force (fun z => s34488 h t7 z)
  have t10 : v a467 = true := force (fun z => s34982 h z t1 t8)
  have t11 : v a545 = true := force (fun z => s34980 h x1 z t8)
  have t12 : v a400 = false := force (fun z => s18163 h x2 z t10)
  have t13 : v a560 = false := force (fun z => s18927 h t11 t2 z)
  have t14 : v a468 = true := force (fun z => s34506 h t12 z t9)
  have t15 : v a554 = true := force (fun z => s26922 h t4 t3 z t13)
  exact s18334 h t5 t14 t15
theorem p75 (h : Rules v units) : v a341 = true → v a406 = true → v a536 = false → v a28 = true → v a1 = true → False := by
  intro x0 x1 x2 x3 x4
  have t0 : v a106 = true := force (fun z => p28 h z)
  have t1 : v a368 = true := force (fun z => p10 h z)
  have t2 : v a352 = true := force (fun z => s35751 h z)
  have t3 : v a485 = true := force (fun z => s35752 h z)
  have t4 : v a360 = true := force (fun z => p8 h z)
  have t5 : v a376 = true := force (fun z => p48 h z)
  have t6 : v a197 = false := force (fun z => s35749 h z)
  have t7 : v a477 = true := force (fun z => s35746 h z)
  have t8 : v a807 = false := force (fun z => p30 h z)
  have t9 : v a513 = false := force (fun z => p70 h z)
  have t10 : v a457 = true := force (fun z => p47 h z)
  have t11 : v a956 = false := force (fun z => p73 h z)
  have t12 : v a353 = true := force (fun z => p9 h z)
  have t13 : v a551 = false := force (fun z => s35750 h z)
  have t14 : v a505 = false := force (fun z => p0 h z)
  have t15 : v a531 = false := force (fun z => p42 h z)
  have t16 : v a506 = false := force (fun z => p1 h z)
  have t17 : v a507 = false := force (fun z => p2 h z)
  have t18 : v a110 = false := force (fun z => s27027 h x4 z t8)
  have t19 : v a279 = false := force (fun z => s15246 h x3 z t5)
  have t20 : v a716 = true := force (fun z => s31286 h t6 t19 z)
  have t21 : v a836 = false := force (fun z => s31277 h z t20)
  have t22 : v a239 = false := force (fun z => s31313 h z t7 t21)
  have t23 : v a478 = true := force (fun z => s22529 h t18 t22 z t9)
  have t24 : v a342 = false := force (fun z => s18181 h z x1 t3)
  have t25 : v a405 = true := force (fun z => s10677 h t24 t4 z)
  have t26 : v a870 = true := force (fun z => s34383 h t25 t23 z)
  have t27 : v a750 = false := force (fun z => s34371 h t26 z)
  have t28 : v a871 = true := force (fun z => s34410 h x1 t3 z)
  have t29 : v a751 = false := force (fun z => s34393 h t28 z)
  have t30 : v a278 = false := force (fun z => s15238 h x3 z t1)
  have t31 : v a369 = true := force (fun z => s24051 h t6 t30 z t9)
  have t32 : v a354 = true := force (fun z => s11034 h t2 z t31)
  have t33 : v a198 = false := force (fun z => s14562 h x4 t0 z)
  have t34 : v a398 = false := force (fun z => s18153 h x0 z t10)
  have t35 : v a286 = true := force (fun z => s31319 h t33 z t34 t11)
  have t36 : v a456 = true := force (fun z => s34382 h t34 z t27)
  have t37 : v a526 = false := force (fun z => s18306 h t12 t36 z)
  have t38 : v a541 = true := force (fun z => s26909 h t14 t37 z t13)
  have t39 : v a462 = false := force (fun z => s18321 h t32 z t38)
  have t40 : v a399 = true := force (fun z => s34407 h z t39 t29)
  have t41 : v a463 = false := force (fun z => s17829 h t35 t40 z)
  have t42 : v a481 = false := force (fun z => p74 h z t41 x0 t25)
  have t43 : v a523 = true := force (fun z => s22539 h t18 t22 t42 z)
  have t44 : v a524 = true := force (fun z => s22540 h t18 t22 t42 z)
  have t45 : v a658 = true := force (fun z => s35488 h t43 z)
  have t46 : v a659 = true := force (fun z => s35525 h t44 z)
  have t47 : v a1018 = false := force (fun z => s35483 h t45 z)
  have t48 : v a1019 = false := force (fun z => s35520 h t46 z)
  have t49 : v a552 = true := force (fun z => s35512 h t16 t15 z t47)
  have t50 : v a559 = true := force (fun z => s35565 h t17 x2 z t48)
  exact s18925 h t38 t49 t50
theorem p76 (h : Rules v units) : v a541 = false → v a240 = false → v a511 = false → v a110 = false → False := by
  intro x0 x1 x2 x3
  have t0 : v a505 = false := force (fun z => p0 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  have t2 : v a442 = true := force (fun z => p3 h z)
  have t3 : v a526 = true := force (fun z => s26909 h t0 z x0 t1)
  have t4 : v a170 = true := force (fun z => s23898 h z x2 x0 t1)
  have t5 : v a484 = false := force (fun z => s18698 h t2 z t3)
  have t6 : v a584 = true := force (fun z => s29581 h t4 z)
  have t7 : v a944 = true := force (fun z => s29658 h x3 x1 t5 z)
  exact s29574 h t6 t7
theorem p77 (h : Rules v units) : v a341 = true → v a762 = false → v a240 = false → v a28 = true → v a1 = true → False := by
  intro x0 x1 x2 x3 x4
  have t0 : v a106 = true := force (fun z => p28 h z)
  have t1 : v a247 = true := force (fun z => p56 h z)
  have t2 : v a516 = false := force (fun z => p49 h z)
  have t3 : v a535 = false := force (fun z => p50 h z)
  have t4 : v a361 = true := force (fun z => p15 h z)
  have t5 : v a376 = true := force (fun z => p48 h z)
  have t6 : v a477 = true := force (fun z => s35746 h z)
  have t7 : v a360 = true := force (fun z => p8 h z)
  have t8 : v a807 = false := force (fun z => p30 h z)
  have t9 : v a368 = true := force (fun z => p10 h z)
  have t10 : v a197 = false := force (fun z => s35749 h z)
  have t11 : v a513 = false := force (fun z => p70 h z)
  have t12 : v a352 = true := force (fun z => s35751 h z)
  have t13 : v a551 = false := force (fun z => s35750 h z)
  have t14 : v a531 = false := force (fun z => p42 h z)
  have t15 : v a457 = true := force (fun z => p47 h z)
  have t16 : v a956 = false := force (fun z => p73 h z)
  have t17 : v a943 = false := force (fun z => p72 h z)
  have t18 : v a221 = false := force (fun z => p40 h z)
  have t19 : v a557 = true := force (fun z => p51 h z)
  have t20 : v a532 = false := force (fun z => p43 h z)
  have t21 : v a506 = false := force (fun z => p1 h z)
  have t22 : v a355 = true := force (fun z => p61 h z)
  have t23 : v a467 = true := force (fun z => s34982 h z t13 x1)
  have t24 : v a552 = false := force (fun z => s18332 h t22 t23 z)
  have t25 : v a1018 = true := force (fun z => s35512 h t21 t14 t24 z)
  have t26 : v a658 = false := force (fun z => s35483 h z t25)
  have t27 : v a523 = false := force (fun z => s35488 h z t26)
  have t28 : v a278 = false := force (fun z => s15238 h x3 z t9)
  have t29 : v a369 = true := force (fun z => s24051 h t10 t28 z t11)
  have t30 : v a354 = true := force (fun z => s11034 h t12 z t29)
  have t31 : v a110 = false := force (fun z => s27027 h x4 z t8)
  have t32 : v a279 = false := force (fun z => s15246 h x3 z t5)
  have t33 : v a716 = true := force (fun z => s31286 h t10 t32 z)
  have t34 : v a836 = false := force (fun z => s31277 h z t33)
  have t35 : v a239 = false := force (fun z => s31313 h z t6 t34)
  have t36 : v a478 = true := force (fun z => s22529 h t31 t35 z t11)
  have t37 : v a511 = false := force (fun z => s18347 h t7 t36 z)
  have t38 : v a541 = true := force (fun z => p76 h z x2 t37 t31)
  have t39 : v a462 = false := force (fun z => s18321 h t30 z t38)
  have t40 : v a486 = true := force (fun z => s22551 h t31 x2 z t3)
  have t41 : v a536 = false := force (fun z => s18372 h t4 t40 z)
  have t42 : v a111 = false := force (fun z => s14611 h x4 z t1)
  have t43 : v a249 = true := force (fun z => s22602 h t42 z t2 t13)
  have t44 : v a598 = true := force (fun z => s31428 h t43 z)
  have t45 : v a958 = false := force (fun z => s31422 h t44 z)
  have t46 : v a198 = false := force (fun z => s14562 h x4 t0 z)
  have t47 : v a398 = false := force (fun z => s18153 h x0 z t15)
  have t48 : v a406 = false := force (fun z => p75 h x0 z t41 x3 x4)
  have t49 : v a400 = false := force (fun z => s18163 h x0 z t23)
  have t50 : v a286 = true := force (fun z => s31319 h t46 z t47 t16)
  have t51 : v a108 = true := force (fun z => s29548 h z t18 t48 t17)
  have t52 : v a220 = false := force (fun z => s14584 h x4 t51 z)
  have t53 : v a399 = true := force (fun z => s31526 h t52 z t39 t45)
  have t54 : v a463 = false := force (fun z => s17829 h t50 t53 z)
  have t55 : v a545 = true := force (fun z => s34980 h t54 z x1)
  have t56 : v a560 = false := force (fun z => s18927 h t55 t19 z)
  have t57 : v a554 = true := force (fun z => s26922 h t21 t20 z t56)
  have t58 : v a251 = true := force (fun z => s22611 h t42 z t27 t56)
  have t59 : v a468 = false := force (fun z => s18334 h t22 z t57)
  have t60 : v a600 = true := force (fun z => s31717 h t58 z)
  have t61 : v a960 = true := force (fun z => s31880 h t52 t49 t59 z)
  exact s31711 h t60 t61
theorem p78 (h : Rules v units) : v a762 = false → v a240 = false → v a28 = true → v a1 = true → False := by
  intro x0 x1 x2 x3
  have t0 : v a376 = true := force (fun z => p48 h z)
  have t1 : v a477 = true := force (fun z => s35746 h z)
  have t2 : v a807 = false := force (fun z => p30 h z)
  have t3 : v a368 = true := force (fun z => p10 h z)
  have t4 : v a513 = false := force (fun z => p70 h z)
  have t5 : v a352 = true := force (fun z => s35751 h z)
  have t6 : v a551 = false := force (fun z => s35750 h z)
  have t7 : v a355 = true := force (fun z => p61 h z)
  have t8 : v a531 = false := force (fun z => p42 h z)
  have t9 : v a360 = true := force (fun z => p8 h z)
  have t10 : v a396 = false := force (fun z => p7 h z)
  have t11 : v a197 = false := force (fun z => s35749 h z)
  have t12 : v a741 = false := force (fun z => p60 h z)
  have t13 : v a557 = true := force (fun z => p51 h z)
  have t14 : v a532 = false := force (fun z => p43 h z)
  have t15 : v a506 = false := force (fun z => p1 h z)
  have t16 : v a278 = false := force (fun z => s15238 h x2 z t3)
  have t17 : v a369 = true := force (fun z => s24051 h t11 t16 z t4)
  have t18 : v a354 = true := force (fun z => s11034 h t5 z t17)
  have t19 : v a110 = false := force (fun z => s27027 h x3 z t2)
  have t20 : v a279 = false := force (fun z => s15246 h x2 z t0)
  have t21 : v a716 = true := force (fun z => s31286 h t11 t20 z)
  have t22 : v a836 = false := force (fun z => s31277 h z t21)
  have t23 : v a239 = false := force (fun z => s31313 h z t1 t22)
  have t24 : v a478 = true := force (fun z => s22529 h t19 t23 z t4)
  have t25 : v a511 = false := force (fun z => s18347 h t9 t24 z)
  have t26 : v a541 = true := force (fun z => p76 h z x1 t25 t19)
  have t27 : v a462 = false := force (fun z => s18321 h t18 z t26)
  have t28 : v a467 = true := force (fun z => s34982 h z t6 x0)
  have t29 : v a542 = true := force (fun z => s34978 h t27 z x0)
  have t30 : v a552 = false := force (fun z => s18332 h t7 t28 z)
  have t31 : v a1018 = true := force (fun z => s35512 h t15 t8 t30 z)
  have t32 : v a658 = false := force (fun z => s35483 h z t31)
  have t33 : v a523 = false := force (fun z => s35488 h z t32)
  have t34 : v a481 = true := force (fun z => s22539 h t19 t23 z t33)
  have t35 : v a863 = true := force (fun z => s33873 h t9 t34 z)
  have t36 : v a743 = false := force (fun z => s33837 h t35 z)
  have t37 : v a341 = false := force (fun z => p77 h z x0 x1 x2 x3)
  have t38 : v a275 = true := force (fun z => s23934 h t11 z t37 t10)
  have t39 : v a345 = false := force (fun z => s15215 h x2 t38 z)
  have t40 : v a347 = false := force (fun z => s15217 h x2 t38 z)
  have t41 : v a426 = true := force (fun z => s33710 h t39 z t12)
  have t42 : v a435 = true := force (fun z => s33860 h t40 z t36)
  have t43 : v a554 = false := force (fun z => s18665 h t41 t29 z)
  have t44 : v a560 = false := force (fun z => s18676 h t42 t13 z)
  exact s26922 h t15 t14 t43 t44
theorem p79 (h : Rules v units) : v a240 = false → v a28 = true → v a1 = true → False := by
  intro x0 x1 x2
  have t0 : v a376 = true := force (fun z => p48 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  have t2 : v a477 = true := force (fun z => s35746 h z)
  have t3 : v a807 = false := force (fun z => p30 h z)
  have t4 : v a513 = false := force (fun z => p70 h z)
  have t5 : v a360 = true := force (fun z => p8 h z)
  have t6 : v a535 = false := force (fun z => p50 h z)
  have t7 : v a361 = true := force (fun z => p15 h z)
  have t8 : v a441 = true := force (fun z => s35745 h z)
  have t9 : v a531 = false := force (fun z => p42 h z)
  have t10 : v a506 = false := force (fun z => p1 h z)
  have t11 : v a507 = false := force (fun z => p2 h z)
  have t12 : v a110 = false := force (fun z => s27027 h x2 z t3)
  have t13 : v a279 = false := force (fun z => s15246 h x1 z t0)
  have t14 : v a716 = true := force (fun z => s31286 h t1 t13 z)
  have t15 : v a836 = false := force (fun z => s31277 h z t14)
  have t16 : v a239 = false := force (fun z => s31313 h z t2 t15)
  have t17 : v a478 = true := force (fun z => s22529 h t12 t16 z t4)
  have t18 : v a511 = false := force (fun z => s18347 h t5 t17 z)
  have t19 : v a486 = true := force (fun z => s22551 h t12 x0 z t6)
  have t20 : v a536 = false := force (fun z => s18372 h t7 t19 z)
  have t21 : v a541 = true := force (fun z => p76 h z x0 t18 t12)
  have t22 : v a762 = true := force (fun z => p78 h z x0 x1 x2)
  have t23 : v a882 = false := force (fun z => s34945 h z t22)
  have t24 : v a481 = false := force (fun z => s34953 h t8 z t23)
  have t25 : v a523 = true := force (fun z => s22539 h t12 t16 t24 z)
  have t26 : v a524 = true := force (fun z => s22540 h t12 t16 t24 z)
  have t27 : v a658 = true := force (fun z => s35488 h t25 z)
  have t28 : v a659 = true := force (fun z => s35525 h t26 z)
  have t29 : v a1018 = false := force (fun z => s35483 h t27 z)
  have t30 : v a1019 = false := force (fun z => s35520 h t28 z)
  have t31 : v a552 = true := force (fun z => s35512 h t10 t9 z t29)
  have t32 : v a559 = true := force (fun z => s35565 h t11 t20 z t30)
  exact s18925 h t21 t31 t32
theorem p80 (h : Rules v units) : v a28 = true → v a1 = true → False := by
  intro x0 x1
  have t0 : v a106 = true := force (fun z => p28 h z)
  have t1 : v a807 = false := force (fun z => p30 h z)
  have t2 : v a376 = true := force (fun z => p48 h z)
  have t3 : v a477 = true := force (fun z => s35746 h z)
  have t4 : v a513 = false := force (fun z => p70 h z)
  have t5 : v a520 = false := force (fun z => p62 h z)
  have t6 : v a221 = false := force (fun z => p40 h z)
  have t7 : v a485 = true := force (fun z => s35752 h z)
  have t8 : v a360 = true := force (fun z => p8 h z)
  have t9 : v a531 = false := force (fun z => p42 h z)
  have t10 : v a506 = false := force (fun z => p1 h z)
  have t11 : v a551 = false := force (fun z => s35750 h z)
  have t12 : v a505 = false := force (fun z => p0 h z)
  have t13 : v a353 = true := force (fun z => p9 h z)
  have t14 : v a396 = false := force (fun z => p7 h z)
  have t15 : v a197 = false := force (fun z => s35749 h z)
  have t16 : v a457 = true := force (fun z => p47 h z)
  have t17 : v a110 = false := force (fun z => s27027 h x1 z t1)
  have t18 : v a203 = false := force (fun z => s14567 h x1 t0 z)
  have t19 : v a198 = false := force (fun z => s14562 h x1 t0 z)
  have t20 : v a279 = false := force (fun z => s15246 h x0 z t2)
  have t21 : v a716 = true := force (fun z => s31286 h t15 t20 z)
  have t22 : v a836 = false := force (fun z => s31277 h z t21)
  have t23 : v a239 = false := force (fun z => s31313 h z t3 t22)
  have t24 : v a478 = true := force (fun z => s22529 h t17 t23 z t4)
  have t25 : v a480 = true := force (fun z => s22536 h t17 t23 z t5)
  have t26 : v a862 = true := force (fun z => s33782 h t8 t25 z)
  have t27 : v a742 = false := force (fun z => s33751 h t26 z)
  have t28 : v a240 = true := force (fun z => p79 h z x0 x1)
  have t29 : v a406 = true := force (fun z => s7605 h t6 t28 z)
  have t30 : v a19 = false := force (fun z => s15135 h z t28 t7)
  have t31 : v a838 = true := force (fun z => s31477 h t28 t7 z)
  have t32 : v a342 = false := force (fun z => s18181 h z t29 t7)
  have t33 : v a718 = false := force (fun z => s31421 h t31 z)
  have t34 : v a405 = true := force (fun z => s10677 h t32 t8 z)
  have t35 : v a281 = true := force (fun z => s31432 h t15 z t33)
  have t36 : v a291 = true := force (fun z => s31434 h t19 z t33)
  have t37 : v a326 = true := force (fun z => s31444 h t18 z t33)
  have t38 : v a870 = true := force (fun z => s34383 h t34 t24 z)
  have t39 : v a386 = false := force (fun z => s15256 h x0 t35 z)
  have t40 : v a35 = true := force (fun z => s1404 h x0 z t35)
  have t41 : v a56 = true := force (fun z => s1488 h t40 z t36)
  have t42 : v a91 = true := force (fun z => s1768 h t40 z t37)
  have t43 : v a750 = false := force (fun z => s34371 h t38 z)
  have t44 : v a743 = true := force (fun z => s33902 h t39 t11 z)
  have t45 : v a863 = false := force (fun z => s33837 h z t44)
  have t46 : v a481 = false := force (fun z => s33873 h t8 z t45)
  have t47 : v a523 = true := force (fun z => s20537 h t30 t23 t46 z)
  have t48 : v a658 = true := force (fun z => s35488 h t47 z)
  have t49 : v a1018 = false := force (fun z => s35483 h t48 z)
  have t50 : v a552 = true := force (fun z => s35512 h t10 t9 z t49)
  have t51 : v a431 = false := force (fun z => s15707 h t41 z t50)
  have t52 : v a541 = false := force (fun z => s15912 h t42 z t50)
  have t53 : v a346 = true := force (fun z => s33771 h z t51 t27)
  have t54 : v a526 = true := force (fun z => s26909 h t12 z t52 t11)
  have t55 : v a275 = false := force (fun z => s15216 h x0 z t53)
  have t56 : v a456 = false := force (fun z => s18306 h t13 z t54)
  have t57 : v a341 = true := force (fun z => s23934 h t15 t55 z t14)
  have t58 : v a398 = true := force (fun z => s34382 h z t56 t43)
  exact s18153 h t57 t58 t16
theorem p81 (h : Rules v units) : v a406 = true → v a341 = true → v a481 = true → v a462 = false → False := by
  intro x0 x1 x2 x3
  have t0 : v a485 = true := force (fun z => s35752 h z)
  have t1 : v a360 = true := force (fun z => p8 h z)
  have t2 : v a342 = false := force (fun z => s18181 h z x0 t0)
  have t3 : v a871 = true := force (fun z => s34410 h x0 t0 z)
  have t4 : v a405 = true := force (fun z => s10677 h t2 t1 z)
  have t5 : v a751 = false := force (fun z => s34393 h t3 z)
  have t6 : v a463 = true := force (fun z => p74 h x2 z x1 t4)
  have t7 : v a399 = true := force (fun z => s34407 h z x3 t5)
  exact s18159 h x1 t7 t6
theorem p82 (h : Rules v units) : v a341 = true → v a481 = true → v a523 = false → v a462 = false → v a1 = true → False := by
  intro x0 x1 x2 x3 x4
  have t0 : v a106 = true := force (fun z => p28 h z)
  have t1 : v a247 = true := force (fun z => p56 h z)
  have t2 : v a516 = false := force (fun z => p49 h z)
  have t3 : v a276 = false := force (fun z => p14 h z)
  have t4 : v a441 = true := force (fun z => s35745 h z)
  have t5 : v a551 = false := force (fun z => s35750 h z)
  have t6 : v a457 = true := force (fun z => p47 h z)
  have t7 : v a956 = false := force (fun z => p73 h z)
  have t8 : v a929 = false := force (fun z => p71 h z)
  have t9 : v a221 = false := force (fun z => p40 h z)
  have t10 : v a557 = true := force (fun z => p51 h z)
  have t11 : v a532 = false := force (fun z => p43 h z)
  have t12 : v a506 = false := force (fun z => p1 h z)
  have t13 : v a355 = true := force (fun z => p61 h z)
  have t14 : v a882 = true := force (fun z => s34953 h t4 x1 z)
  have t15 : v a762 = false := force (fun z => s34945 h t14 z)
  have t16 : v a467 = true := force (fun z => s34982 h z t5 t15)
  have t17 : v a28 = false := force (fun z => p80 h z x4)
  have t18 : v a686 = true := force (fun z => s27004 h t17 t3 z)
  have t19 : v a806 = false := force (fun z => s26982 h z t18)
  have t20 : v a111 = false := force (fun z => s14611 h x4 z t1)
  have t21 : v a249 = true := force (fun z => s22602 h t20 z t2 t5)
  have t22 : v a598 = true := force (fun z => s31428 h t21 z)
  have t23 : v a958 = false := force (fun z => s31422 h t22 z)
  have t24 : v a198 = false := force (fun z => s14562 h x4 t0 z)
  have t25 : v a398 = false := force (fun z => s18153 h x0 z t6)
  have t26 : v a400 = false := force (fun z => s18163 h x0 z t16)
  have t27 : v a286 = true := force (fun z => s31319 h t24 z t25 t7)
  have t28 : v a406 = false := force (fun z => p81 h z x0 x1 x3)
  have t29 : v a17 = true := force (fun z => s27260 h z t9 t28 t8)
  have t30 : v a220 = false := force (fun z => s27001 h t29 z t19)
  have t31 : v a399 = true := force (fun z => s31526 h t30 z x3 t23)
  have t32 : v a463 = false := force (fun z => s17829 h t27 t31 z)
  have t33 : v a545 = true := force (fun z => s34980 h t32 z t15)
  have t34 : v a560 = false := force (fun z => s18927 h t33 t10 z)
  have t35 : v a554 = true := force (fun z => s26922 h t12 t11 z t34)
  have t36 : v a251 = true := force (fun z => s22611 h t20 z x2 t34)
  have t37 : v a468 = false := force (fun z => s18334 h t13 z t35)
  have t38 : v a600 = true := force (fun z => s31717 h t36 z)
  have t39 : v a960 = true := force (fun z => s31880 h t30 t26 t37 z)
  exact s31711 h t38 t39
theorem p83 (h : Rules v units) : v a545 = true → v a467 = true → v a523 = false → v a7 = false → v a1 = true → False := by
  intro x0 x1 x2 x3 x4
  have t0 : v a106 = true := force (fun z => p28 h z)
  have t1 : v a276 = false := force (fun z => p14 h z)
  have t2 : v a557 = true := force (fun z => p51 h z)
  have t3 : v a532 = false := force (fun z => p43 h z)
  have t4 : v a506 = false := force (fun z => p1 h z)
  have t5 : v a355 = true := force (fun z => p61 h z)
  have t6 : v a28 = false := force (fun z => p80 h z x4)
  have t7 : v a686 = true := force (fun z => s27004 h t6 t1 z)
  have t8 : v a806 = false := force (fun z => s26982 h z t7)
  have t9 : v a109 = false := force (fun z => s26989 h x4 z t8)
  have t10 : v a203 = false := force (fun z => s14567 h x4 t0 z)
  have t11 : v a327 = false := force (fun z => s18128 h z x0 t2)
  have t12 : v a560 = false := force (fun z => s18927 h x0 t2 z)
  have t13 : v a719 = true := force (fun z => s31567 h t10 t11 z)
  have t14 : v a554 = true := force (fun z => s26922 h t4 t3 z t12)
  have t15 : v a173 = true := force (fun z => s19894 h x3 z x2 t12)
  have t16 : v a839 = false := force (fun z => s31543 h z t13)
  have t17 : v a468 = false := force (fun z => s18334 h t5 z t14)
  have t18 : v a587 = true := force (fun z => s30092 h t15 z)
  have t19 : v a234 = false := force (fun z => s31604 h z x1 t16)
  have t20 : v a947 = false := force (fun z => s30085 h t18 z)
  exact s30235 h t9 t19 t17 t20
theorem p84 (h : Rules v units) : v a523 = false → v a240 = false → v a1 = true → False := by
  intro x0 x1 x2
  have t0 : v a106 = true := force (fun z => p28 h z)
  have t1 : v a442 = true := force (fun z => p3 h z)
  have t2 : v a247 = true := force (fun z => p56 h z)
  have t3 : v a513 = false := force (fun z => p70 h z)
  have t4 : v a807 = false := force (fun z => p30 h z)
  have t5 : v a351 = false := force (fun z => p6 h z)
  have t6 : v a276 = false := force (fun z => p14 h z)
  have t7 : v a360 = true := force (fun z => p8 h z)
  have t8 : v a551 = false := force (fun z => s35750 h z)
  have t9 : v a355 = true := force (fun z => p61 h z)
  have t10 : v a531 = false := force (fun z => p42 h z)
  have t11 : v a441 = true := force (fun z => s35745 h z)
  have t12 : v a352 = true := force (fun z => s35751 h z)
  have t13 : v a396 = false := force (fun z => p7 h z)
  have t14 : v a197 = false := force (fun z => s35749 h z)
  have t15 : v a741 = false := force (fun z => p60 h z)
  have t16 : v a532 = false := force (fun z => p43 h z)
  have t17 : v a506 = false := force (fun z => p1 h z)
  have t18 : v a557 = true := force (fun z => p51 h z)
  have t19 : v a28 = false := force (fun z => p80 h z x2)
  have t20 : v a927 = true := force (fun z => s27074 h t19 t6 t5 z)
  have t21 : v a567 = false := force (fun z => s27020 h z t20)
  have t22 : v a6 = false := force (fun z => s27021 h z t21)
  have t23 : v a110 = false := force (fun z => s27027 h x2 z t4)
  have t24 : v a162 = false := force (fun z => s3989 h t23 z x1)
  have t25 : v a8 = false := force (fun z => s451 h t22 z t24)
  have t26 : v a177 = true := force (fun z => s19905 h t25 z t10 t8)
  have t27 : v a585 = true := force (fun z => s29704 h t26 z)
  have t28 : v a945 = false := force (fun z => s29696 h t27 z)
  have t29 : v a686 = true := force (fun z => s27004 h t19 t6 z)
  have t30 : v a806 = false := force (fun z => s26982 h z t29)
  have t31 : v a109 = false := force (fun z => s26989 h x2 z t30)
  have t32 : v a232 = false := force (fun z => s7896 h z x1 t1)
  have t33 : v a231 = false := force (fun z => s7946 h z t32 t2)
  have t34 : v a450 = true := force (fun z => s22473 h t31 t33 z t3)
  have t35 : v a354 = true := force (fun z => s11036 h t12 z t34)
  have t36 : v a239 = false := force (fun z => s8170 h z x1 t2)
  have t37 : v a478 = true := force (fun z => s22529 h t23 t36 z t3)
  have t38 : v a511 = false := force (fun z => s18347 h t7 t37 z)
  have t39 : v a541 = true := force (fun z => p76 h z x1 t38 t23)
  have t40 : v a462 = false := force (fun z => s18321 h t35 z t39)
  have t41 : v a233 = true := force (fun z => s29799 h t31 z t40 t28)
  have t42 : v a111 = false := force (fun z => s14611 h x2 z t2)
  have t43 : v a161 = false := force (fun z => s3983 h t42 z t36)
  have t44 : v a7 = false := force (fun z => s443 h t22 z t43)
  have t45 : v a205 = false := force (fun z => s14569 h x2 t0 z)
  have t46 : v a481 = true := force (fun z => s22539 h t23 t36 z x0)
  have t47 : v a863 = true := force (fun z => s33873 h t7 t46 z)
  have t48 : v a882 = true := force (fun z => s34953 h t11 t46 z)
  have t49 : v a453 = true := force (fun z => s12918 h t11 z t46)
  have t50 : v a743 = false := force (fun z => s33837 h t47 z)
  have t51 : v a762 = false := force (fun z => s34945 h t48 z)
  have t52 : v a467 = true := force (fun z => s34982 h z t8 t51)
  have t53 : v a542 = true := force (fun z => s34978 h t40 z t51)
  have t54 : v a553 = false := force (fun z => s18333 h t9 t52 z)
  have t55 : v a1019 = true := force (fun z => s35561 h t17 t10 t54 z)
  have t56 : v a659 = false := force (fun z => s35520 h z t55)
  have t57 : v a525 = false := force (fun z => s35526 h z t56)
  have t58 : v a482 = true := force (fun z => s22541 h t23 t36 z t57)
  have t59 : v a883 = true := force (fun z => s35012 h t11 t58 z)
  have t60 : v a763 = false := force (fun z => s35003 h t59 z)
  have t61 : v a341 = false := force (fun z => p82 h z t46 x0 t40 x2)
  have t62 : v a397 = true := force (fun z => s10613 h t61 t12 z)
  have t63 : v a275 = true := force (fun z => s23934 h t14 z t61 t13)
  have t64 : v a873 = true := force (fun z => s34499 h t62 t49 z)
  have t65 : v a753 = false := force (fun z => s34488 h t64 z)
  have t66 : v a545 = false := force (fun z => p83 h z t52 x0 t44 x2)
  have t67 : v a427 = true := force (fun z => s34536 h z t66 t65)
  have t68 : v a345 = false := force (fun z => s17673 h t63 z t67)
  have t69 : v a426 = true := force (fun z => s33710 h t68 z t15)
  have t70 : v a428 = true := force (fun z => s33856 h t68 z t50)
  have t71 : v a554 = false := force (fun z => s18665 h t69 t53 z)
  have t72 : v a560 = true := force (fun z => s26922 h t17 t16 t71 z)
  have t73 : v a335 = false := force (fun z => s18136 h z t18 t72)
  have t74 : v a548 = false := force (fun z => s18671 h t70 z t72)
  have t75 : v a720 = true := force (fun z => s31739 h t45 t73 z)
  have t76 : v a464 = true := force (fun z => s35047 h z t74 t60)
  have t77 : v a840 = false := force (fun z => s31710 h z t75)
  exact s31776 h t41 t76 t77
theorem p85 (h : Rules v units) : v a240 = false → v a1 = true → False := by
  intro x0 x1
  have t0 : v a807 = false := force (fun z => p30 h z)
  have t1 : v a351 = false := force (fun z => p6 h z)
  have t2 : v a276 = false := force (fun z => p14 h z)
  have t3 : v a247 = true := force (fun z => p56 h z)
  have t4 : v a535 = false := force (fun z => p50 h z)
  have t5 : v a513 = false := force (fun z => p70 h z)
  have t6 : v a361 = true := force (fun z => p15 h z)
  have t7 : v a360 = true := force (fun z => p8 h z)
  have t8 : v a531 = false := force (fun z => p42 h z)
  have t9 : v a506 = false := force (fun z => p1 h z)
  have t10 : v a507 = false := force (fun z => p2 h z)
  have t11 : v a28 = false := force (fun z => p80 h z x1)
  have t12 : v a927 = true := force (fun z => s27074 h t11 t2 t1 z)
  have t13 : v a567 = false := force (fun z => s27020 h z t12)
  have t14 : v a6 = false := force (fun z => s27021 h z t13)
  have t15 : v a110 = false := force (fun z => s27027 h x1 z t0)
  have t16 : v a111 = false := force (fun z => s14611 h x1 z t3)
  have t17 : v a239 = false := force (fun z => s8170 h z x0 t3)
  have t18 : v a486 = true := force (fun z => s22551 h t15 x0 z t4)
  have t19 : v a161 = false := force (fun z => s3983 h t16 z t17)
  have t20 : v a478 = true := force (fun z => s22529 h t15 t17 z t5)
  have t21 : v a536 = false := force (fun z => s18372 h t6 t18 z)
  have t22 : v a511 = false := force (fun z => s18347 h t7 t20 z)
  have t23 : v a541 = true := force (fun z => p76 h z x0 t22 t15)
  have t24 : v a523 = true := force (fun z => p84 h z x0 x1)
  have t25 : v a658 = true := force (fun z => s35488 h t24 z)
  have t26 : v a481 = false := force (fun z => s18359 h t7 z t24)
  have t27 : v a1018 = false := force (fun z => s35483 h t25 z)
  have t28 : v a524 = true := force (fun z => s19823 h t14 t19 t26 z)
  have t29 : v a552 = true := force (fun z => s35512 h t9 t8 z t27)
  have t30 : v a659 = true := force (fun z => s35525 h t28 z)
  have t31 : v a559 = false := force (fun z => s18925 h t23 t29 z)
  have t32 : v a1019 = false := force (fun z => s35520 h t30 z)
  exact s35565 h t10 t21 t31 t32
theorem p86 (h : Rules v units) : v a341 = true → v a750 = false → v a354 = true → v a481 = true → v a406 = true → False := by
  intro x0 x1 x2 x3 x4
  have t0 : v a457 = true := force (fun z => p47 h z)
  have t1 : v a353 = true := force (fun z => p9 h z)
  have t2 : v a551 = false := force (fun z => s35750 h z)
  have t3 : v a505 = false := force (fun z => p0 h z)
  have t4 : v a398 = false := force (fun z => s18153 h x0 z t0)
  have t5 : v a462 = true := force (fun z => p81 h x4 x0 x3 z)
  have t6 : v a456 = true := force (fun z => s34382 h t4 z x1)
  have t7 : v a541 = false := force (fun z => s18321 h x2 t5 z)
  have t8 : v a526 = false := force (fun z => s18306 h t1 t6 z)
  exact s26909 h t3 t8 t7 t2
theorem p87 (h : Rules v units) : v a239 = false → v a523 = false → v a1 = true → False := by
  intro x0 x1 x2
  have t0 : v a247 = true := force (fun z => p56 h z)
  have t1 : v a807 = false := force (fun z => p30 h z)
  have t2 : v a351 = false := force (fun z => p6 h z)
  have t3 : v a276 = false := force (fun z => p14 h z)
  have t4 : v a221 = false := force (fun z => p40 h z)
  have t5 : v a106 = true := force (fun z => p28 h z)
  have t6 : v a513 = false := force (fun z => p70 h z)
  have t7 : v a360 = true := force (fun z => p8 h z)
  have t8 : v a516 = false := force (fun z => p49 h z)
  have t9 : v a352 = true := force (fun z => s35751 h z)
  have t10 : v a535 = false := force (fun z => p50 h z)
  have t11 : v a531 = false := force (fun z => p42 h z)
  have t12 : v a441 = true := force (fun z => s35745 h z)
  have t13 : v a396 = false := force (fun z => p7 h z)
  have t14 : v a197 = false := force (fun z => s35749 h z)
  have t15 : v a532 = false := force (fun z => p43 h z)
  have t16 : v a506 = false := force (fun z => p1 h z)
  have t17 : v a557 = true := force (fun z => p51 h z)
  have t18 : v a505 = false := force (fun z => p0 h z)
  have t19 : v a551 = false := force (fun z => s35750 h z)
  have t20 : v a442 = true := force (fun z => p3 h z)
  have t21 : v a353 = true := force (fun z => p9 h z)
  have t22 : v a485 = true := force (fun z => s35752 h z)
  have t23 : v a41 = false := force (fun z => p11 h z)
  have t24 : v a198 = false := force (fun z => s14562 h x2 t5 z)
  have t25 : v a240 = true := force (fun z => p85 h z x2)
  have t26 : v a838 = true := force (fun z => s31477 h t25 t22 z)
  have t27 : v a718 = false := force (fun z => s31421 h t26 z)
  have t28 : v a291 = true := force (fun z => s31434 h t24 z t27)
  have t29 : v a281 = true := force (fun z => s31432 h t14 z t27)
  have t30 : v a406 = true := force (fun z => s7605 h t4 t25 z)
  have t31 : v a342 = false := force (fun z => s18181 h z t30 t22)
  have t32 : v a405 = true := force (fun z => s10677 h t31 t7 z)
  have t33 : v a28 = false := force (fun z => p80 h z x2)
  have t34 : v a927 = true := force (fun z => s27074 h t33 t3 t2 z)
  have t35 : v a567 = false := force (fun z => s27020 h z t34)
  have t36 : v a6 = false := force (fun z => s27021 h z t35)
  have t37 : v a686 = true := force (fun z => s27004 h t33 t3 z)
  have t38 : v a806 = false := force (fun z => s26982 h z t37)
  have t39 : v a109 = false := force (fun z => s26989 h x2 z t38)
  have t40 : v a110 = false := force (fun z => s27027 h x2 z t1)
  have t41 : v a111 = false := force (fun z => s14611 h x2 z t0)
  have t42 : v a205 = false := force (fun z => s14569 h x2 t5 z)
  have t43 : v a161 = false := force (fun z => s3983 h t41 z x0)
  have t44 : v a478 = true := force (fun z => s22529 h t40 x0 z t6)
  have t45 : v a481 = true := force (fun z => s22539 h t40 x0 z x1)
  have t46 : v a7 = false := force (fun z => s443 h t36 z t43)
  have t47 : v a511 = false := force (fun z => s18347 h t7 t44 z)
  have t48 : v a450 = true := force (fun z => s12894 h t12 z t44)
  have t49 : v a870 = true := force (fun z => s34383 h t32 t44 z)
  have t50 : v a863 = true := force (fun z => s33873 h t7 t45 z)
  have t51 : v a882 = true := force (fun z => s34953 h t12 t45 z)
  have t52 : v a873 = true := force (fun z => s34509 h t32 t45 z)
  have t53 : v a171 = true := force (fun z => s19885 h t46 z t8 t19)
  have t54 : v a354 = true := force (fun z => s11036 h t9 z t48)
  have t55 : v a750 = false := force (fun z => s34371 h t49 z)
  have t56 : v a743 = false := force (fun z => s33837 h t50 z)
  have t57 : v a762 = false := force (fun z => s34945 h t51 z)
  have t58 : v a753 = false := force (fun z => s34488 h t52 z)
  have t59 : v a585 = true := force (fun z => s29703 h t53 z)
  have t60 : v a386 = true := force (fun z => s33902 h z t19 t56)
  have t61 : v a467 = true := force (fun z => s34982 h z t19 t57)
  have t62 : v a458 = true := force (fun z => s34976 h z t10 t57)
  have t63 : v a431 = true := force (fun z => s34538 h z t19 t58)
  have t64 : v a945 = false := force (fun z => s29696 h t59 z)
  have t65 : v a553 = false := force (fun z => s17799 h t29 t60 z)
  have t66 : v a545 = false := force (fun z => p83 h z t61 x1 t46 x2)
  have t67 : v a292 = true := force (fun z => s9564 h t28 z t63)
  have t68 : v a1019 = true := force (fun z => s35561 h t16 t11 t65 z)
  have t69 : v a427 = true := force (fun z => s34536 h z t66 t58)
  have t70 : v a435 = false := force (fun z => s17923 h t67 z t17)
  have t71 : v a659 = false := force (fun z => s35520 h z t68)
  have t72 : v a347 = true := force (fun z => s33860 h z t70 t56)
  have t73 : v a525 = false := force (fun z => s35526 h z t71)
  have t74 : v a482 = true := force (fun z => s22541 h t40 x0 z t73)
  have t75 : v a883 = true := force (fun z => s35012 h t12 t74 z)
  have t76 : v a763 = false := force (fun z => s35003 h t75 z)
  have t77 : v a341 = false := force (fun z => p86 h z t55 t54 t45 t30)
  have t78 : v a275 = true := force (fun z => s23934 h t14 z t77 t13)
  have t79 : v a346 = false := force (fun z => s17677 h t78 z t63)
  have t80 : v a345 = false := force (fun z => s17673 h t78 z t69)
  have t81 : v a432 = true := force (fun z => s33858 h t79 z t56)
  have t82 : v a209 = true := force (fun z => s31446 h z t79 t27)
  have t83 : v a428 = true := force (fun z => s33856 h t80 z t56)
  have t84 : v a554 = false := force (fun z => s17920 h t28 t81 z)
  have t85 : v a107 = false := force (fun z => s15998 h z t82 t72)
  have t86 : v a560 = true := force (fun z => s26922 h t16 t15 t84 z)
  have t87 : v a335 = false := force (fun z => s18136 h z t17 t86)
  have t88 : v a548 = false := force (fun z => s18671 h t83 z t86)
  have t89 : v a720 = true := force (fun z => s31739 h t42 t87 z)
  have t90 : v a464 = true := force (fun z => s35047 h z t88 t76)
  have t91 : v a840 = false := force (fun z => s31710 h z t89)
  have t92 : v a233 = false := force (fun z => s31776 h z t90 t91)
  have t93 : v a225 = false := force (fun z => s31766 h z t81 t91)
  have t94 : v a462 = true := force (fun z => s29799 h t39 t92 z t64)
  have t95 : v a541 = false := force (fun z => s18321 h t54 t94 z)
  have t96 : v a526 = true := force (fun z => s26909 h t18 z t95 t19)
  have t97 : v a79 = true := force (fun z => s21896 h z t47 t95 t19)
  have t98 : v a484 = false := force (fun z => s18698 h t20 z t96)
  have t99 : v a456 = false := force (fun z => s18306 h t21 z t96)
  have t100 : v a570 = true := force (fun z => s27294 h t97 z)
  have t101 : v a930 = false := force (fun z => s27286 h t100 z)
  have t102 : v a162 = true := force (fun z => s27394 h t36 z t98 t101)
  have t103 : v a825 = true := force (fun z => s29768 h t102 t22 z)
  have t104 : v a705 = false := force (fun z => s29695 h t103 z)
  have t105 : v a131 = true := force (fun z => s29737 h z t79 t104)
  have t106 : v a108 = true := force (fun z => s29711 h z t93 t104)
  have t107 : v a3 = false := force (fun z => s14711 h z t105 t72)
  have t108 : v a226 = false := force (fun z => s14590 h x2 t106 z)
  have t109 : v a5 = false := force (fun z => s209 h t107 z t23)
  have t110 : v a216 = false := force (fun z => s7136 h z t108 t72)
  have t111 : v a154 = true := force (fun z => s27392 h t109 z t99 t101)
  have t112 : v a706 = true := force (fun z => s29877 h t85 t110 z)
  have t113 : v a826 = true := force (fun z => s29938 h t111 t62 z)
  exact s29862 h t113 t112
theorem p88 (h : Rules v units) : v a481 = true → v a239 = true → v a1 = true → False := by
  intro x0 x1 x2
  have t0 : v a221 = false := force (fun z => p40 h z)
  have t1 : v a485 = true := force (fun z => s35752 h z)
  have t2 : v a106 = true := force (fun z => p28 h z)
  have t3 : v a513 = false := force (fun z => p70 h z)
  have t4 : v a360 = true := force (fun z => p8 h z)
  have t5 : v a441 = true := force (fun z => s35745 h z)
  have t6 : v a352 = true := force (fun z => s35751 h z)
  have t7 : v a551 = false := force (fun z => s35750 h z)
  have t8 : v a557 = true := force (fun z => p51 h z)
  have t9 : v a396 = false := force (fun z => p7 h z)
  have t10 : v a197 = false := force (fun z => s35749 h z)
  have t11 : v a532 = false := force (fun z => p43 h z)
  have t12 : v a506 = false := force (fun z => p1 h z)
  have t13 : v a198 = false := force (fun z => s14562 h x2 t2 z)
  have t14 : v a240 = true := force (fun z => p85 h z x2)
  have t15 : v a838 = true := force (fun z => s31477 h t14 t1 z)
  have t16 : v a718 = false := force (fun z => s31421 h t15 z)
  have t17 : v a291 = true := force (fun z => s31434 h t13 z t16)
  have t18 : v a406 = true := force (fun z => s7605 h t0 t14 z)
  have t19 : v a342 = false := force (fun z => s18181 h z t18 t1)
  have t20 : v a405 = true := force (fun z => s10677 h t19 t4 z)
  have t21 : v a205 = false := force (fun z => s14569 h x2 t2 z)
  have t22 : v a478 = true := force (fun z => s13619 h z x0 t3)
  have t23 : v a863 = true := force (fun z => s33873 h t4 x0 z)
  have t24 : v a873 = true := force (fun z => s34509 h t20 x0 z)
  have t25 : v a840 = true := force (fun z => s31782 h x1 x0 z)
  have t26 : v a450 = true := force (fun z => s12894 h t5 z t22)
  have t27 : v a870 = true := force (fun z => s34383 h t20 t22 z)
  have t28 : v a743 = false := force (fun z => s33837 h t23 z)
  have t29 : v a753 = false := force (fun z => s34488 h t24 z)
  have t30 : v a720 = false := force (fun z => s31710 h t25 z)
  have t31 : v a354 = true := force (fun z => s11036 h t6 z t26)
  have t32 : v a750 = false := force (fun z => s34371 h t27 z)
  have t33 : v a431 = true := force (fun z => s34538 h z t7 t29)
  have t34 : v a335 = true := force (fun z => s31739 h t21 z t30)
  have t35 : v a341 = false := force (fun z => p86 h z t32 t31 x0 t18)
  have t36 : v a560 = false := force (fun z => s18136 h t34 t8 z)
  have t37 : v a275 = true := force (fun z => s23934 h t10 z t35 t9)
  have t38 : v a554 = true := force (fun z => s26922 h t12 t11 z t36)
  have t39 : v a346 = false := force (fun z => s17677 h t37 z t33)
  have t40 : v a432 = false := force (fun z => s17920 h t17 z t38)
  exact s33858 h t39 t40 t28
theorem p89 (h : Rules v units) : v a341 = true → v a523 = false → v a1 = true → False := by
  intro x0 x1 x2
  have t0 : v a221 = false := force (fun z => p40 h z)
  have t1 : v a360 = true := force (fun z => p8 h z)
  have t2 : v a485 = true := force (fun z => s35752 h z)
  have t3 : v a106 = true := force (fun z => p28 h z)
  have t4 : v a351 = false := force (fun z => p6 h z)
  have t5 : v a449 = true := force (fun z => p4 h z)
  have t6 : v a457 = true := force (fun z => p47 h z)
  have t7 : v a276 = false := force (fun z => p14 h z)
  have t8 : v a513 = false := force (fun z => p70 h z)
  have t9 : v a352 = true := force (fun z => s35751 h z)
  have t10 : v a479 = true := force (fun z => p41 h z)
  have t11 : v a197 = false := force (fun z => s35749 h z)
  have t12 : v a353 = true := force (fun z => p9 h z)
  have t13 : v a551 = false := force (fun z => s35750 h z)
  have t14 : v a505 = false := force (fun z => p0 h z)
  have t15 : v a532 = false := force (fun z => p43 h z)
  have t16 : v a506 = false := force (fun z => p1 h z)
  have t17 : v a557 = true := force (fun z => p51 h z)
  have t18 : v a28 = false := force (fun z => p80 h z x2)
  have t19 : v a927 = true := force (fun z => s27074 h t18 t7 t4 z)
  have t20 : v a567 = false := force (fun z => s27020 h z t19)
  have t21 : v a6 = false := force (fun z => s27021 h z t20)
  have t22 : v a239 = true := force (fun z => p87 h z x1 x2)
  have t23 : v a481 = false := force (fun z => p88 h z t22 x2)
  have t24 : v a161 = true := force (fun z => s19822 h t21 z t23 x1)
  have t25 : v a825 = true := force (fun z => s29766 h t24 t10 z)
  have t26 : v a705 = false := force (fun z => s29695 h t25 z)
  have t27 : v a203 = false := force (fun z => s14567 h x2 t3 z)
  have t28 : v a240 = true := force (fun z => p85 h z x2)
  have t29 : v a838 = true := force (fun z => s31477 h t28 t2 z)
  have t30 : v a718 = false := force (fun z => s31421 h t29 z)
  have t31 : v a326 = true := force (fun z => s31444 h t27 z t30)
  have t32 : v a281 = true := force (fun z => s31432 h t11 z t30)
  have t33 : v a406 = true := force (fun z => s7605 h t0 t28 z)
  have t34 : v a342 = false := force (fun z => s18181 h z t33 t2)
  have t35 : v a405 = true := force (fun z => s10677 h t34 t1 z)
  have t36 : v a205 = false := force (fun z => s14569 h x2 t3 z)
  have t37 : v a397 = false := force (fun z => s18145 h x0 z t5)
  have t38 : v a398 = false := force (fun z => s18153 h x0 z t6)
  have t39 : v a275 = false := force (fun z => s8844 h z t7 x0)
  have t40 : v a411 = true := force (fun z => s23949 h t11 t39 t34 z)
  have t41 : v a410 = true := force (fun z => s23948 h t11 t39 t34 z)
  have t42 : v a634 = true := force (fun z => s34577 h t40 z)
  have t43 : v a633 = true := force (fun z => s34491 h t41 z)
  have t44 : v a994 = false := force (fun z => s34575 h t42 z)
  have t45 : v a993 = false := force (fun z => s34489 h t43 z)
  have t46 : v a453 = true := force (fun z => s34650 h t37 z x1 t44)
  have t47 : v a450 = true := force (fun z => s34545 h t37 z t8 t45)
  have t48 : v a863 = true := force (fun z => s33863 h t9 t46 z)
  have t49 : v a511 = false := force (fun z => s18291 h t9 t47 z)
  have t50 : v a743 = false := force (fun z => s33837 h t48 z)
  have t51 : v a478 = true := force (fun z => s13603 h z t10 t49)
  have t52 : v a386 = true := force (fun z => s33902 h z t13 t50)
  have t53 : v a870 = true := force (fun z => s34383 h t35 t51 z)
  have t54 : v a837 = true := force (fun z => s31380 h t22 t51 z)
  have t55 : v a331 = true := force (fun z => s9206 h t32 z t52)
  have t56 : v a750 = false := force (fun z => s34371 h t53 z)
  have t57 : v a717 = false := force (fun z => s31335 h t54 z)
  have t58 : v a327 = true := force (fun z => s10442 h t31 z t55)
  have t59 : v a456 = true := force (fun z => s34382 h t38 z t56)
  have t60 : v a280 = true := force (fun z => s31345 h t11 z t57)
  have t61 : v a545 = false := force (fun z => s18128 h t58 z t17)
  have t62 : v a526 = false := force (fun z => s18306 h t12 t59 z)
  have t63 : v a382 = true := force (fun z => s33900 h z t61 t50)
  have t64 : v a541 = true := force (fun z => s26909 h t14 t62 z t13)
  have t65 : v a381 = false := force (fun z => s17787 h t60 z t64)
  have t66 : v a542 = true := force (fun z => s33898 h t65 z t50)
  have t67 : v a214 = true := force (fun z => s31456 h z t65 t30)
  have t68 : v a554 = false := force (fun z => s18125 h t31 t66 z)
  have t69 : v a261 = true := force (fun z => s7414 h t67 z t63)
  have t70 : v a560 = true := force (fun z => s26922 h t16 t15 t68 z)
  have t71 : v a113 = false := force (fun z => s14625 h x2 z t69)
  have t72 : v a335 = false := force (fun z => s18136 h z t17 t70)
  have t73 : v a260 = true := force (fun z => s29721 h t71 z t26)
  have t74 : v a720 = true := force (fun z => s31739 h t36 t72 z)
  have t75 : v a840 = true := force (fun z => s31806 h t73 t66 z)
  exact s31710 h t75 t74
theorem p90 (h : Rules v units) : v a541 = true → v a523 = false → v a1 = true → False := by
  intro x0 x1 x2
  have t0 : v a247 = true := force (fun z => p56 h z)
  have t1 : v a516 = false := force (fun z => p49 h z)
  have t2 : v a551 = false := force (fun z => s35750 h z)
  have t3 : v a106 = true := force (fun z => p28 h z)
  have t4 : v a351 = false := force (fun z => p6 h z)
  have t5 : v a276 = false := force (fun z => p14 h z)
  have t6 : v a477 = true := force (fun z => s35746 h z)
  have t7 : v a352 = true := force (fun z => s35751 h z)
  have t8 : v a396 = false := force (fun z => p7 h z)
  have t9 : v a221 = false := force (fun z => p40 h z)
  have t10 : v a485 = true := force (fun z => s35752 h z)
  have t11 : v a531 = false := force (fun z => p42 h z)
  have t12 : v a506 = false := force (fun z => p1 h z)
  have t13 : v a741 = false := force (fun z => p60 h z)
  have t14 : v a277 = false := force (fun z => p18 h z)
  have t15 : v a197 = false := force (fun z => s35749 h z)
  have t16 : v a1004 = false := force (fun z => p39 h z)
  have t17 : v a557 = true := force (fun z => p51 h z)
  have t18 : v a240 = true := force (fun z => p85 h z x2)
  have t19 : v a406 = true := force (fun z => s7605 h t9 t18 z)
  have t20 : v a421 = true := force (fun z => s12278 h t19 z t10)
  have t21 : v a341 = false := force (fun z => p89 h z x1 x2)
  have t22 : v a275 = true := force (fun z => s23934 h t15 z t21 t8)
  have t23 : v a344 = false := force (fun z => s17667 h t22 z t20)
  have t24 : v a397 = true := force (fun z => s10613 h t21 t7 z)
  have t25 : v a28 = false := force (fun z => p80 h z x2)
  have t26 : v a927 = true := force (fun z => s27074 h t25 t5 t4 z)
  have t27 : v a567 = false := force (fun z => s27020 h z t26)
  have t28 : v a6 = false := force (fun z => s27021 h z t27)
  have t29 : v a239 = true := force (fun z => p87 h z x1 x2)
  have t30 : v a481 = false := force (fun z => p88 h z t29 x2)
  have t31 : v a161 = true := force (fun z => s19822 h t28 z t30 x1)
  have t32 : v a823 = true := force (fun z => s29536 h t31 t6 z)
  have t33 : v a703 = false := force (fun z => s29487 h t32 z)
  have t34 : v a482 = false := force (fun z => s13699 h t30 z x1)
  have t35 : v a198 = false := force (fun z => s14562 h x2 t3 z)
  have t36 : v a836 = true := force (fun z => s31313 h t29 t6 z)
  have t37 : v a716 = false := force (fun z => s31277 h t36 z)
  have t38 : v a289 = true := force (fun z => s31288 h t35 z t37)
  have t39 : v a203 = false := force (fun z => s14567 h x2 t3 z)
  have t40 : v a838 = true := force (fun z => s31477 h t18 t10 z)
  have t41 : v a718 = false := force (fun z => s31421 h t40 z)
  have t42 : v a326 = true := force (fun z => s31444 h t39 z t41)
  have t43 : v a111 = false := force (fun z => s14611 h x2 z t0)
  have t44 : v a249 = true := force (fun z => s22602 h t43 z t1 t2)
  have t45 : v a598 = true := force (fun z => s31428 h t44 z)
  have t46 : v a958 = false := force (fun z => s31422 h t45 z)
  have t47 : v a205 = false := force (fun z => s14569 h x2 t3 z)
  have t48 : v a202 = false := force (fun z => s14566 h x2 t3 z)
  have t49 : v a526 = false := force (fun z => s14286 h z t11 x0)
  have t50 : v a327 = true := force (fun z => s10444 h t42 z x0)
  have t51 : v a553 = false := force (fun z => s18124 h t42 x0 z)
  have t52 : v a320 = true := force (fun z => s31507 h t48 z t49 t46)
  have t53 : v a545 = false := force (fun z => s18128 h t50 z t17)
  have t54 : v a785 = true := force (fun z => s35638 h t11 t51 z)
  have t55 : v a1019 = true := force (fun z => s35561 h t12 t11 t51 z)
  have t56 : v a290 = true := force (fun z => s9474 h t38 z t52)
  have t57 : v a905 = false := force (fun z => s35622 h z t54)
  have t58 : v a659 = false := force (fun z => s35520 h z t55)
  have t59 : v a426 = false := force (fun z => s17907 h t56 z x0)
  have t60 : v a525 = false := force (fun z => s35526 h z t58)
  have t61 : v a345 = true := force (fun z => s33710 h z t59 t13)
  have t62 : v a224 = true := force (fun z => s31466 h z t59 t41)
  have t63 : v a504 = false := force (fun z => s13717 h t34 z t60)
  have t64 : v a427 = false := force (fun z => s17673 h t22 t61 z)
  have t65 : v a108 = false := force (fun z => s14588 h x2 z t62)
  have t66 : v a366 = true := force (fun z => s24042 h t15 t14 z t63)
  have t67 : v a753 = true := force (fun z => s34536 h t64 t53 z)
  have t68 : v a223 = true := force (fun z => s29501 h t65 z t33)
  have t69 : v a624 = true := force (fun z => s33963 h t66 z)
  have t70 : v a873 = false := force (fun z => s34488 h z t67)
  have t71 : v a984 = false := force (fun z => s33960 h t69 z)
  have t72 : v a453 = false := force (fun z => s34499 h t24 z t70)
  have t73 : v a560 = true := force (fun z => s35190 h t72 x1 z t16)
  have t74 : v a538 = false := force (fun z => s35647 h z t73 t57)
  have t75 : v a335 = false := force (fun z => s18136 h z t17 t73)
  have t76 : v a423 = true := force (fun z => s34063 h t23 z t74 t71)
  have t77 : v a720 = true := force (fun z => s31739 h t47 t75 z)
  have t78 : v a840 = true := force (fun z => s31762 h t68 t76 z)
  exact s31710 h t78 t77
theorem p91 (h : Rules v units) : v a523 = false → v a1 = true → False := by
  intro x0 x1
  have t0 : v a106 = true := force (fun z => p28 h z)
  have t1 : v a221 = false := force (fun z => p40 h z)
  have t2 : v a485 = true := force (fun z => s35752 h z)
  have t3 : v a477 = true := force (fun z => s35746 h z)
  have t4 : v a277 = false := force (fun z => p18 h z)
  have t5 : v a396 = false := force (fun z => p7 h z)
  have t6 : v a197 = false := force (fun z => s35749 h z)
  have t7 : v a551 = false := force (fun z => s35750 h z)
  have t8 : v a505 = false := force (fun z => p0 h z)
  have t9 : v a352 = true := force (fun z => s35751 h z)
  have t10 : v a1003 = false := force (fun z => p38 h z)
  have t11 : v a513 = false := force (fun z => p70 h z)
  have t12 : v a1004 = false := force (fun z => p39 h z)
  have t13 : v a240 = true := force (fun z => p85 h z x1)
  have t14 : v a406 = true := force (fun z => s7605 h t1 t13 z)
  have t15 : v a421 = true := force (fun z => s12278 h t14 z t2)
  have t16 : v a198 = false := force (fun z => s14562 h x1 t0 z)
  have t17 : v a239 = true := force (fun z => p87 h z x0 x1)
  have t18 : v a836 = true := force (fun z => s31313 h t17 t3 z)
  have t19 : v a716 = false := force (fun z => s31277 h t18 z)
  have t20 : v a289 = true := force (fun z => s31288 h t16 z t19)
  have t21 : v a481 = false := force (fun z => p88 h z t17 x1)
  have t22 : v a502 = false := force (fun z => s13701 h t21 z x0)
  have t23 : v a365 = true := force (fun z => s24040 h t6 t4 z t22)
  have t24 : v a623 = true := force (fun z => s33841 h t23 z)
  have t25 : v a983 = false := force (fun z => s33838 h t24 z)
  have t26 : v a341 = false := force (fun z => p89 h z x0 x1)
  have t27 : v a275 = true := force (fun z => s23934 h t6 z t26 t5)
  have t28 : v a344 = false := force (fun z => s17667 h t27 z t15)
  have t29 : v a541 = false := force (fun z => p90 h z x0 x1)
  have t30 : v a526 = true := force (fun z => s26909 h t8 z t29 t7)
  have t31 : v a420 = false := force (fun z => s17892 h t20 z t30)
  have t32 : v a740 = true := force (fun z => s33670 h t28 t31 z)
  have t33 : v a528 = true := force (fun z => s33918 h t28 t31 z t25)
  have t34 : v a860 = false := force (fun z => s33656 h z t32)
  have t35 : v a450 = false := force (fun z => s33673 h t9 z t34)
  have t36 : v a453 = false := force (fun z => s13171 h t35 z t11)
  have t37 : v a548 = true := force (fun z => s35075 h t35 t11 z t10)
  have t38 : v a560 = true := force (fun z => s35190 h t36 x0 z t12)
  exact s18917 h t33 t37 t38
theorem p92 (h : Rules v units) : v a239 = false → v a1 = true → False := by
  intro x0 x1
  have t0 : v a807 = false := force (fun z => p30 h z)
  have t1 : v a276 = false := force (fun z => p14 h z)
  have t2 : v a221 = false := force (fun z => p40 h z)
  have t3 : v a899 = false := force (fun z => p69 h z)
  have t4 : v a505 = false := force (fun z => p0 h z)
  have t5 : v a353 = true := force (fun z => p9 h z)
  have t6 : v a506 = false := force (fun z => p1 h z)
  have t7 : v a531 = false := force (fun z => p42 h z)
  have t8 : v a485 = true := force (fun z => s35752 h z)
  have t9 : v a106 = true := force (fun z => p28 h z)
  have t10 : v a1002 = false := force (fun z => p37 h z)
  have t11 : v a513 = false := force (fun z => p70 h z)
  have t12 : v a520 = false := force (fun z => p62 h z)
  have t13 : v a360 = true := force (fun z => p8 h z)
  have t14 : v a551 = false := force (fun z => s35750 h z)
  have t15 : v a446 = true := force (fun z => p22 h z)
  have t16 : v a457 = true := force (fun z => p47 h z)
  have t17 : v a396 = false := force (fun z => p7 h z)
  have t18 : v a197 = false := force (fun z => s35749 h z)
  have t19 : v a203 = false := force (fun z => s14567 h x1 t9 z)
  have t20 : v a240 = true := force (fun z => p85 h z x1)
  have t21 : v a838 = true := force (fun z => s31477 h t20 t8 z)
  have t22 : v a718 = false := force (fun z => s31421 h t21 z)
  have t23 : v a326 = true := force (fun z => s31444 h t19 z t22)
  have t24 : v a523 = true := force (fun z => p91 h z x1)
  have t25 : v a658 = true := force (fun z => s35488 h t24 z)
  have t26 : v a1018 = false := force (fun z => s35483 h t25 z)
  have t27 : v a552 = true := force (fun z => s35512 h t6 t7 z t26)
  have t28 : v a541 = false := force (fun z => s18123 h t23 z t27)
  have t29 : v a545 = false := force (fun z => s14445 h t28 z t14)
  have t30 : v a526 = true := force (fun z => s26909 h t4 z t28 t14)
  have t31 : v a456 = false := force (fun z => s18306 h t5 z t30)
  have t32 : v a527 = true := force (fun z => s35000 h t31 z t29 t10)
  have t33 : v a481 = false := force (fun z => s18359 h t13 z t24)
  have t34 : v a560 = false := force (fun z => s35555 h t24 z t3)
  have t35 : v a406 = true := force (fun z => s7605 h t2 t20 z)
  have t36 : v a342 = false := force (fun z => s18181 h z t35 t8)
  have t37 : v a405 = true := force (fun z => s10677 h t36 t13 z)
  have t38 : v a421 = true := force (fun z => s12278 h t35 z t8)
  have t39 : v a28 = false := force (fun z => p80 h z x1)
  have t40 : v a686 = true := force (fun z => s27004 h t39 t1 z)
  have t41 : v a806 = false := force (fun z => s26982 h z t40)
  have t42 : v a109 = false := force (fun z => s26989 h x1 z t41)
  have t43 : v a110 = false := force (fun z => s27027 h x1 z t0)
  have t44 : v a204 = false := force (fun z => s14568 h x1 t9 z)
  have t45 : v a478 = true := force (fun z => s22529 h t43 x0 z t11)
  have t46 : v a480 = true := force (fun z => s22536 h t43 x0 z t12)
  have t47 : v a244 = false := force (fun z => s8203 h x0 z t33)
  have t48 : v a524 = true := force (fun z => s22540 h t43 x0 t33 z)
  have t49 : v a511 = false := force (fun z => s18347 h t13 t45 z)
  have t50 : v a512 = false := force (fun z => s18348 h t13 t45 z)
  have t51 : v a860 = true := force (fun z => s33677 h t13 t45 z)
  have t52 : v a870 = true := force (fun z => s34383 h t37 t45 z)
  have t53 : v a862 = true := force (fun z => s33782 h t13 t46 z)
  have t54 : v a502 = true := force (fun z => s22576 h t43 t47 z t34)
  have t55 : v a659 = true := force (fun z => s35525 h t48 z)
  have t56 : v a170 = true := force (fun z => s23898 h z t49 t28 t14)
  have t57 : v a740 = false := force (fun z => s33656 h t51 z)
  have t58 : v a750 = false := force (fun z => s34371 h t52 z)
  have t59 : v a742 = false := force (fun z => s33751 h t53 z)
  have t60 : v a883 = true := force (fun z => s35022 h t15 t54 z)
  have t61 : v a1019 = false := force (fun z => s35520 h t55 z)
  have t62 : v a584 = true := force (fun z => s29581 h t56 z)
  have t63 : v a398 = true := force (fun z => s34382 h z t31 t58)
  have t64 : v a763 = false := force (fun z => s35003 h t60 z)
  have t65 : v a944 = false := force (fun z => s29574 h t62 z)
  have t66 : v a341 = false := force (fun z => s18153 h z t63 t16)
  have t67 : v a232 = true := force (fun z => s29656 h t42 z t31 t65)
  have t68 : v a275 = true := force (fun z => s23934 h t18 z t66 t17)
  have t69 : v a344 = false := force (fun z => s17667 h t68 z t38)
  have t70 : v a420 = true := force (fun z => s33670 h t69 z t57)
  have t71 : v a422 = true := force (fun z => s33767 h t69 z t59)
  have t72 : v a546 = false := force (fun z => s18647 h t70 t32 z)
  have t73 : v a559 = true := force (fun z => s35571 h t50 t72 z t61)
  have t74 : v a331 = false := force (fun z => s18134 h z t27 t73)
  have t75 : v a536 = false := force (fun z => s18660 h t71 z t73)
  have t76 : v a719 = true := force (fun z => s31569 h t44 t74 z)
  have t77 : v a458 = true := force (fun z => s35039 h z t75 t64)
  have t78 : v a839 = false := force (fun z => s31543 h z t76)
  exact s31600 h t67 t77 t78
theorem p93 (h : Rules v units) : v a341 = true → v a1 = true → False := by
  intro x0 x1
  have t0 : v a221 = false := force (fun z => p40 h z)
  have t1 : v a360 = true := force (fun z => p8 h z)
  have t2 : v a506 = false := force (fun z => p1 h z)
  have t3 : v a531 = false := force (fun z => p42 h z)
  have t4 : v a485 = true := force (fun z => s35752 h z)
  have t5 : v a106 = true := force (fun z => p28 h z)
  have t6 : v a505 = false := force (fun z => p0 h z)
  have t7 : v a551 = false := force (fun z => s35750 h z)
  have t8 : v a353 = true := force (fun z => p9 h z)
  have t9 : v a449 = true := force (fun z => p4 h z)
  have t10 : v a457 = true := force (fun z => p47 h z)
  have t11 : v a276 = false := force (fun z => p14 h z)
  have t12 : v a197 = false := force (fun z => s35749 h z)
  have t13 : v a479 = true := force (fun z => p41 h z)
  have t14 : v a513 = false := force (fun z => p70 h z)
  have t15 : v a352 = true := force (fun z => s35751 h z)
  have t16 : v a203 = false := force (fun z => s14567 h x1 t5 z)
  have t17 : v a240 = true := force (fun z => p85 h z x1)
  have t18 : v a838 = true := force (fun z => s31477 h t17 t4 z)
  have t19 : v a718 = false := force (fun z => s31421 h t18 z)
  have t20 : v a326 = true := force (fun z => s31444 h t16 z t19)
  have t21 : v a523 = true := force (fun z => p91 h z x1)
  have t22 : v a658 = true := force (fun z => s35488 h t21 z)
  have t23 : v a1018 = false := force (fun z => s35483 h t22 z)
  have t24 : v a552 = true := force (fun z => s35512 h t2 t3 z t23)
  have t25 : v a541 = false := force (fun z => s18123 h t20 z t24)
  have t26 : v a526 = true := force (fun z => s26909 h t6 z t25 t7)
  have t27 : v a456 = false := force (fun z => s18306 h t8 z t26)
  have t28 : v a406 = true := force (fun z => s7605 h t0 t17 z)
  have t29 : v a342 = false := force (fun z => s18181 h z t28 t4)
  have t30 : v a405 = true := force (fun z => s10677 h t29 t1 z)
  have t31 : v a397 = false := force (fun z => s18145 h x0 z t9)
  have t32 : v a398 = false := force (fun z => s18153 h x0 z t10)
  have t33 : v a275 = false := force (fun z => s8844 h z t11 x0)
  have t34 : v a750 = true := force (fun z => s34382 h t32 t27 z)
  have t35 : v a410 = true := force (fun z => s23948 h t12 t33 t29 z)
  have t36 : v a870 = false := force (fun z => s34371 h z t34)
  have t37 : v a633 = true := force (fun z => s34491 h t35 z)
  have t38 : v a478 = false := force (fun z => s34383 h t30 z t36)
  have t39 : v a993 = false := force (fun z => s34489 h t37 z)
  have t40 : v a511 = true := force (fun z => s13603 h t38 t13 z)
  have t41 : v a450 = true := force (fun z => s34545 h t31 z t14 t39)
  exact s18291 h t15 t41 t40
theorem p94 (h : Rules v units) : v a983 = false → v a1 = true → False := by
  intro x0 x1
  have t0 : v a352 = true := force (fun z => s35751 h z)
  have t1 : v a1004 = false := force (fun z => p39 h z)
  have t2 : v a197 = false := force (fun z => s35749 h z)
  have t3 : v a396 = false := force (fun z => p7 h z)
  have t4 : v a221 = false := force (fun z => p40 h z)
  have t5 : v a506 = false := force (fun z => p1 h z)
  have t6 : v a531 = false := force (fun z => p42 h z)
  have t7 : v a485 = true := force (fun z => s35752 h z)
  have t8 : v a106 = true := force (fun z => p28 h z)
  have t9 : v a505 = false := force (fun z => p0 h z)
  have t10 : v a360 = true := force (fun z => p8 h z)
  have t11 : v a351 = false := force (fun z => p6 h z)
  have t12 : v a276 = false := force (fun z => p14 h z)
  have t13 : v a513 = false := force (fun z => p70 h z)
  have t14 : v a477 = true := force (fun z => s35746 h z)
  have t15 : v a551 = false := force (fun z => s35750 h z)
  have t16 : v a535 = false := force (fun z => p50 h z)
  have t17 : v a28 = false := force (fun z => p80 h z x1)
  have t18 : v a927 = true := force (fun z => s27074 h t17 t12 t11 z)
  have t19 : v a567 = false := force (fun z => s27020 h z t18)
  have t20 : v a6 = false := force (fun z => s27021 h z t19)
  have t21 : v a203 = false := force (fun z => s14567 h x1 t8 z)
  have t22 : v a240 = true := force (fun z => p85 h z x1)
  have t23 : v a838 = true := force (fun z => s31477 h t22 t7 z)
  have t24 : v a718 = false := force (fun z => s31421 h t23 z)
  have t25 : v a326 = true := force (fun z => s31444 h t21 z t24)
  have t26 : v a523 = true := force (fun z => p91 h z x1)
  have t27 : v a658 = true := force (fun z => s35488 h t26 z)
  have t28 : v a1018 = false := force (fun z => s35483 h t27 z)
  have t29 : v a552 = true := force (fun z => s35512 h t5 t6 z t28)
  have t30 : v a541 = false := force (fun z => s18123 h t25 z t29)
  have t31 : v a526 = true := force (fun z => s26909 h t9 z t30 t15)
  have t32 : v a198 = false := force (fun z => s14562 h x1 t8 z)
  have t33 : v a239 = true := force (fun z => p92 h z x1)
  have t34 : v a836 = true := force (fun z => s31313 h t33 t14 z)
  have t35 : v a716 = false := force (fun z => s31277 h t34 z)
  have t36 : v a289 = true := force (fun z => s31288 h t32 z t35)
  have t37 : v a420 = false := force (fun z => s17892 h t36 z t31)
  have t38 : v a406 = true := force (fun z => s7605 h t4 t22 z)
  have t39 : v a421 = true := force (fun z => s12278 h t38 z t7)
  have t40 : v a341 = false := force (fun z => p93 h z x1)
  have t41 : v a275 = true := force (fun z => s23934 h t2 z t40 t3)
  have t42 : v a344 = false := force (fun z => s17667 h t41 z t39)
  have t43 : v a740 = true := force (fun z => s33670 h t42 t37 z)
  have t44 : v a860 = false := force (fun z => s33656 h z t43)
  have t45 : v a478 = false := force (fun z => s33677 h t10 z t44)
  have t46 : v a161 = true := force (fun z => s19812 h t20 z t45 t13)
  have t47 : v a823 = true := force (fun z => s29536 h t46 t14 z)
  have t48 : v a703 = false := force (fun z => s29487 h t47 z)
  have t49 : v a450 = false := force (fun z => s33673 h t0 z t44)
  have t50 : v a549 = true := force (fun z => s35183 h t49 t13 z t1)
  have t51 : v a209 = true := force (fun z => s31296 h z t42 t35)
  have t52 : v a291 = true := force (fun z => s31434 h t32 z t24)
  have t53 : v a431 = false := force (fun z => s17918 h t52 z t29)
  have t54 : v a204 = false := force (fun z => s14568 h x1 t8 z)
  have t55 : v a346 = true := force (fun z => s33923 h z t53 t15 x0)
  have t56 : v a422 = true := force (fun z => s33920 h t42 z t16 x0)
  have t57 : v a528 = true := force (fun z => s33918 h t42 t37 z x0)
  have t58 : v a225 = true := force (fun z => s7126 h t51 z t55)
  have t59 : v a536 = false := force (fun z => s17902 h t36 t56 z)
  have t60 : v a905 = true := force (fun z => s35633 h t57 t50 z)
  have t61 : v a108 = false := force (fun z => s14589 h x1 z t58)
  have t62 : v a785 = false := force (fun z => s35622 h t60 z)
  have t63 : v a223 = true := force (fun z => s29501 h t61 z t48)
  have t64 : v a559 = true := force (fun z => s35646 h t59 z t62)
  have t65 : v a839 = true := force (fun z => s31590 h t63 t56 z)
  have t66 : v a331 = false := force (fun z => s18134 h z t29 t64)
  have t67 : v a719 = false := force (fun z => s31543 h t65 z)
  exact s31569 h t54 t66 t67
theorem p95 (h : Rules v units) : v a1 = true → False := by
  intro x0
  have t0 : v a106 = true := force (fun z => p28 h z)
  have t1 : v a351 = false := force (fun z => p6 h z)
  have t2 : v a221 = false := force (fun z => p40 h z)
  have t3 : v a485 = true := force (fun z => s35752 h z)
  have t4 : v a531 = false := force (fun z => p42 h z)
  have t5 : v a506 = false := force (fun z => p1 h z)
  have t6 : v a551 = false := force (fun z => s35750 h z)
  have t7 : v a505 = false := force (fun z => p0 h z)
  have t8 : v a396 = false := force (fun z => p7 h z)
  have t9 : v a352 = true := force (fun z => s35751 h z)
  have t10 : v a360 = true := force (fun z => p8 h z)
  have t11 : v a1002 = false := force (fun z => p37 h z)
  have t12 : v a513 = false := force (fun z => p70 h z)
  have t13 : v a898 = false := force (fun z => p68 h z)
  have t14 : v a477 = true := force (fun z => s35746 h z)
  have t15 : v a276 = false := force (fun z => p14 h z)
  have t16 : v a42 = false := force (fun z => p16 h z)
  have t17 : v a277 = false := force (fun z => p18 h z)
  have t18 : v a197 = false := force (fun z => s35749 h z)
  have t19 : v a446 = true := force (fun z => p22 h z)
  have t20 : v a899 = false := force (fun z => p69 h z)
  have t21 : v a507 = false := force (fun z => p2 h z)
  have t22 : v a198 = false := force (fun z => s14562 h x0 t0 z)
  have t23 : v a203 = false := force (fun z => s14567 h x0 t0 z)
  have t24 : v a204 = false := force (fun z => s14568 h x0 t0 z)
  have t25 : v a28 = false := force (fun z => p80 h z x0)
  have t26 : v a927 = true := force (fun z => s27074 h t25 t15 t1 z)
  have t27 : v a567 = false := force (fun z => s27020 h z t26)
  have t28 : v a6 = false := force (fun z => s27021 h z t27)
  have t29 : v a240 = true := force (fun z => p85 h z x0)
  have t30 : v a406 = true := force (fun z => s7605 h t2 t29 z)
  have t31 : v a838 = true := force (fun z => s31477 h t29 t3 z)
  have t32 : v a421 = true := force (fun z => s12278 h t30 z t3)
  have t33 : v a718 = false := force (fun z => s31421 h t31 z)
  have t34 : v a291 = true := force (fun z => s31434 h t22 z t33)
  have t35 : v a326 = true := force (fun z => s31444 h t23 z t33)
  have t36 : v a523 = true := force (fun z => p91 h z x0)
  have t37 : v a658 = true := force (fun z => s35488 h t36 z)
  have t38 : v a560 = false := force (fun z => s35555 h t36 z t20)
  have t39 : v a453 = false := force (fun z => s18303 h t9 z t36)
  have t40 : v a1018 = false := force (fun z => s35483 h t37 z)
  have t41 : v a464 = false := force (fun z => s13175 h t39 z t12)
  have t42 : v a552 = true := force (fun z => s35512 h t5 t4 z t40)
  have t43 : v a354 = true := force (fun z => s24002 h t18 t15 z t41)
  have t44 : v a431 = false := force (fun z => s17918 h t34 z t42)
  have t45 : v a541 = false := force (fun z => s18123 h t35 z t42)
  have t46 : v a545 = false := force (fun z => s14445 h t45 z t6)
  have t47 : v a526 = true := force (fun z => s26909 h t7 z t45 t6)
  have t48 : v a239 = true := force (fun z => p92 h z x0)
  have t49 : v a836 = true := force (fun z => s31313 h t48 t14 z)
  have t50 : v a716 = false := force (fun z => s31277 h t49 z)
  have t51 : v a289 = true := force (fun z => s31288 h t22 z t50)
  have t52 : v a420 = false := force (fun z => s17892 h t51 z t47)
  have t53 : v a341 = false := force (fun z => p93 h z x0)
  have t54 : v a275 = true := force (fun z => s23934 h t18 z t53 t8)
  have t55 : v a344 = false := force (fun z => s17667 h t54 z t32)
  have t56 : v a740 = true := force (fun z => s33670 h t55 t52 z)
  have t57 : v a209 = true := force (fun z => s31296 h z t55 t50)
  have t58 : v a860 = false := force (fun z => s33656 h z t56)
  have t59 : v a450 = false := force (fun z => s33673 h t9 z t58)
  have t60 : v a478 = false := force (fun z => s33677 h t10 z t58)
  have t61 : v a512 = true := force (fun z => s34997 h t59 z t46 t11)
  have t62 : v a161 = true := force (fun z => s19812 h t28 z t60 t12)
  have t63 : v a546 = false := force (fun z => s35499 h t61 z t13)
  have t64 : v a823 = true := force (fun z => s29536 h t62 t14 z)
  have t65 : v a703 = false := force (fun z => s29487 h t64 z)
  have t66 : v a983 = true := force (fun z => p94 h z x0)
  have t67 : v a623 = false := force (fun z => s33838 h z t66)
  have t68 : v a357 = false := force (fun z => s33840 h z t67)
  have t69 : v a365 = false := force (fun z => s33841 h z t67)
  have t70 : v a475 = true := force (fun z => s24013 h t18 t15 t68 z)
  have t71 : v a502 = true := force (fun z => s21399 h t16 t69 z t38)
  have t72 : v a503 = true := force (fun z => s24041 h t18 t17 t69 z)
  have t73 : v a524 = true := force (fun z => s13261 h t39 t70 z)
  have t74 : v a883 = true := force (fun z => s35022 h t19 t71 z)
  have t75 : v a884 = true := force (fun z => s35109 h t19 t72 z)
  have t76 : v a659 = true := force (fun z => s35525 h t73 z)
  have t77 : v a763 = false := force (fun z => s35003 h t74 z)
  have t78 : v a764 = false := force (fun z => s35089 h t75 z)
  have t79 : v a1019 = false := force (fun z => s35520 h t76 z)
  have t80 : v a514 = true := force (fun z => s35027 h t59 z t77)
  have t81 : v a463 = true := force (fun z => s35045 h z t63 t77)
  have t82 : v a550 = false := force (fun z => s35543 h t80 z t20)
  have t83 : v a862 = true := force (fun z => s33778 h t43 t81 z)
  have t84 : v a465 = true := force (fun z => s35142 h z t82 t78)
  have t85 : v a742 = false := force (fun z => s33751 h t83 z)
  have t86 : v a864 = true := force (fun z => s33992 h t43 t84 z)
  have t87 : v a346 = true := force (fun z => s33771 h z t44 t85)
  have t88 : v a422 = true := force (fun z => s33767 h t55 z t85)
  have t89 : v a744 = false := force (fun z => s33959 h t86 z)
  have t90 : v a107 = false := force (fun z => s15997 h z t57 t87)
  have t91 : v a536 = false := force (fun z => s17902 h t51 t88 z)
  have t92 : v a377 = true := force (fun z => s34027 h z t91 t89)
  have t93 : v a213 = true := force (fun z => s29499 h t90 z t65)
  have t94 : v a559 = true := force (fun z => s35565 h t21 t91 z t79)
  have t95 : v a839 = true := force (fun z => s31578 h t93 t92 z)
  have t96 : v a331 = false := force (fun z => s18134 h z t42 t94)
  have t97 : v a719 = false := force (fun z => s31543 h t95 z)
  exact s31569 h t24 t96 t97
theorem p96 (h : Rules v units) : v a107 = false → False := by
  intro x0
  have t0 : v a1 = false := force (fun z => p95 h z)
  have t1 : v a210 = false := force (fun z => p13 h z)
  have t2 : v a351 = false := force (fun z => p6 h z)
  exact s19005 h t0 x0 t1 t2
theorem p97 (h : Rules v units) : v a213 = true → False := by
  intro x0
  have t0 : v a107 = true := force (fun z => p96 h z)
  have t1 : v a376 = true := force (fun z => p48 h z)
  exact s16027 h t0 x0 t1
theorem p98 (h : Rules v units) : v a111 = false → v a381 = false → v a468 = false → v a406 = false → v a400 = false → v a467 = true → v a523 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6
  have t0 : v a221 = false := force (fun z => p40 h z)
  have t1 : v a929 = false := force (fun z => p71 h z)
  have t2 : v a351 = false := force (fun z => p6 h z)
  have t3 : v a276 = false := force (fun z => p14 h z)
  have t4 : v a551 = false := force (fun z => s35750 h z)
  have t5 : v a516 = false := force (fun z => p49 h z)
  have t6 : v a1 = false := force (fun z => p95 h z)
  have t7 : v a197 = false := force (fun z => s35749 h z)
  have t8 : v a199 = false := force (fun z => p21 h z)
  have t9 : v a240 = false := force (fun z => s7605 h t0 z x3)
  have t10 : v a110 = true := force (fun z => s27233 h t6 z t9 t1)
  have t11 : v a581 = true := force (fun z => s29394 h t10 z)
  have t12 : v a941 = false := force (fun z => s29393 h t11 z)
  have t13 : v a119 = true := force (fun z => s29426 h z t3 t2 t12)
  have t14 : v a17 = true := force (fun z => s27260 h z t0 x3 t1)
  have t15 : v a249 = true := force (fun z => s22602 h x0 z t5 t4)
  have t16 : v a251 = true := force (fun z => s19177 h t6 x0 z x6)
  have t17 : v a598 = true := force (fun z => s31428 h t15 z)
  have t18 : v a600 = true := force (fun z => s31717 h t16 z)
  have t19 : v a958 = false := force (fun z => s31422 h t17 z)
  have t20 : v a960 = false := force (fun z => s31711 h t18 z)
  have t21 : v a280 = true := force (fun z => s31492 h t7 z x1 t19)
  have t22 : v a220 = true := force (fun z => s31880 h z x4 x2 t20)
  have t23 : v a300 = true := force (fun z => s31831 h t8 z x2 t20)
  have t24 : v a2 = false := force (fun z => s14644 h z t13 t21)
  have t25 : v a806 = true := force (fun z => s27001 h t14 t22 z)
  have t26 : v a121 = false := force (fun z => s16338 h z t23 x5)
  have t27 : v a686 = false := force (fun z => s26982 h t25 z)
  exact s26992 h t24 t26 t27
theorem p99 (h : Rules v units) : v a300 = false → v a2 = false → v a417 = true → v a560 = false → v a120 = false → v a523 = false → False := by
  intro x0 x1 x2 x3 x4 x5
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a532 = false := force (fun z => p43 h z)
  have t2 : v a355 = true := force (fun z => p61 h z)
  have t3 : v a199 = false := force (fun z => p21 h z)
  have t4 : v a554 = true := force (fun z => s26922 h t0 t1 z x3)
  have t5 : v a468 = false := force (fun z => s18334 h t2 z t4)
  have t6 : v a960 = true := force (fun z => s31831 h t3 x0 t5 z)
  have t7 : v a732 = true := force (fun z => s32984 h x0 t5 z)
  have t8 : v a600 = false := force (fun z => s31711 h z t6)
  have t9 : v a852 = false := force (fun z => s32934 h z t7)
  have t10 : v a251 = false := force (fun z => s31717 h z t8)
  have t11 : v a288 = false := force (fun z => s32965 h z x2 t9)
  have t12 : v a20 = true := force (fun z => s20609 h z t10 x5 x3)
  have t13 : v a928 = true := force (fun z => s27134 h x1 x4 t11 z)
  have t14 : v a568 = true := force (fun z => s27080 h t12 z)
  exact s27078 h t14 t13
theorem p100 (h : Rules v units) : v a560 = false → v a120 = false → v a542 = true → v a406 = false → v a400 = false → v a467 = true → v a523 = false → v a239 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7
  have t0 : v a531 = false := force (fun z => p42 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  have t2 : v a221 = false := force (fun z => p40 h z)
  have t3 : v a1 = false := force (fun z => p95 h z)
  have t4 : v a929 = false := force (fun z => p71 h z)
  have t5 : v a351 = false := force (fun z => p6 h z)
  have t6 : v a276 = false := force (fun z => p14 h z)
  have t7 : v a532 = false := force (fun z => p43 h z)
  have t8 : v a506 = false := force (fun z => p1 h z)
  have t9 : v a355 = true := force (fun z => p61 h z)
  have t10 : v a247 = true := force (fun z => p56 h z)
  have t11 : v a296 = false := force (fun z => p5 h z)
  have t12 : v a240 = false := force (fun z => s7605 h t2 z x3)
  have t13 : v a110 = true := force (fun z => s27233 h t3 z t12 t4)
  have t14 : v a581 = true := force (fun z => s29394 h t13 z)
  have t15 : v a941 = false := force (fun z => s29393 h t14 z)
  have t16 : v a119 = true := force (fun z => s29426 h z t6 t5 t15)
  have t17 : v a223 = false := force (fun z => s7603 h t2 z x3)
  have t18 : v a421 = true := force (fun z => s24944 h t17 z t0 t1)
  have t19 : v a17 = true := force (fun z => s27260 h z t2 x3 t4)
  have t20 : v a222 = false := force (fun z => s7593 h t2 z x7)
  have t21 : v a554 = true := force (fun z => s26922 h t8 t7 z x0)
  have t22 : v a417 = true := force (fun z => s24933 h t20 z x6 x0)
  have t23 : v a468 = false := force (fun z => s18334 h t9 z t21)
  have t24 : v a381 = false := force (fun z => s18455 h z x2 t21)
  have t25 : v a111 = true := force (fun z => p98 h z t24 t23 x3 x4 x5 x6)
  have t26 : v a823 = true := force (fun z => s29506 h t25 t10 z)
  have t27 : v a703 = false := force (fun z => s29487 h t26 z)
  have t28 : v a289 = true := force (fun z => s29511 h x1 z t27)
  have t29 : v a850 = true := force (fun z => s32753 h t28 t18 z)
  have t30 : v a730 = false := force (fun z => s32726 h t29 z)
  have t31 : v a280 = true := force (fun z => s32746 h z t24 t30)
  have t32 : v a2 = false := force (fun z => s14644 h z t16 t31)
  have t33 : v a300 = true := force (fun z => p99 h z t32 t22 x0 x1 x6)
  have t34 : v a121 = false := force (fun z => s16338 h z t33 x5)
  have t35 : v a927 = true := force (fun z => s27063 h t32 t34 t11 z)
  have t36 : v a686 = true := force (fun z => s26992 h t32 t34 z)
  have t37 : v a567 = false := force (fun z => s27020 h z t35)
  have t38 : v a806 = false := force (fun z => s26982 h z t36)
  have t39 : v a19 = false := force (fun z => s27022 h z t37)
  have t40 : v a220 = false := force (fun z => s27001 h t19 z t38)
  have t41 : v a20 = false := force (fun z => s1067 h t39 z x7)
  have t42 : v a960 = true := force (fun z => s31880 h t40 x4 t23 z)
  have t43 : v a251 = true := force (fun z => s20609 h t41 z x6 x0)
  have t44 : v a600 = false := force (fun z => s31711 h z t42)
  exact s31717 h t43 t44
theorem p101 (h : Rules v units) : v a958 = false → v a399 = false → v a280 = false → v a463 = true → v a560 = true → v a119 = true → v a763 = false → v a17 = true → v a542 = true → v a462 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have t0 : v a557 = true := force (fun z => p51 h z)
  have t1 : v a199 = false := force (fun z => p21 h z)
  have t2 : v a197 = false := force (fun z => s35749 h z)
  have t3 : v a390 = false := force (fun z => s18466 h z t0 x4)
  have t4 : v a299 = true := force (fun z => s31501 h t1 z x9 x0)
  have t5 : v a381 = true := force (fun z => s31492 h t2 x2 z x0)
  have t6 : v a220 = true := force (fun z => s31526 h z x1 x9 x0)
  have t7 : v a121 = false := force (fun z => s16334 h z t4 x3)
  have t8 : v a383 = true := force (fun z => s11772 h t5 z x8)
  have t9 : v a806 = true := force (fun z => s27001 h x7 t6 z)
  have t10 : v a548 = false := force (fun z => s18461 h t8 z x4)
  have t11 : v a686 = false := force (fun z => s26982 h t9 z)
  have t12 : v a464 = true := force (fun z => s35047 h z t10 x6)
  have t13 : v a2 = true := force (fun z => s26992 h z t7 t11)
  have t14 : v a852 = true := force (fun z => s32981 h t4 t12 z)
  have t15 : v a282 = false := force (fun z => s14646 h t13 x5 z)
  have t16 : v a732 = false := force (fun z => s32934 h t14 z)
  exact s32960 h t15 t3 t16
theorem p102 (h : Rules v units) : v a462 = false → v a481 = true → v a341 = true → v a523 = false → v a239 = false → False := by
  intro x0 x1 x2 x3 x4
  have t0 : v a833 = false := force (fun z => p35 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  have t2 : v a360 = true := force (fun z => p8 h z)
  have t3 : v a355 = true := force (fun z => p61 h z)
  have t4 : v a506 = false := force (fun z => p1 h z)
  have t5 : v a413 = true := force (fun z => p57 h z)
  have t6 : v a956 = false := force (fun z => p73 h z)
  have t7 : v a531 = false := force (fun z => p42 h z)
  have t8 : v a929 = false := force (fun z => p71 h z)
  have t9 : v a1 = false := force (fun z => p95 h z)
  have t10 : v a807 = false := force (fun z => p30 h z)
  have t11 : v a821 = false := force (fun z => p31 h z)
  have t12 : v a441 = true := force (fun z => s35745 h z)
  have t13 : v a276 = false := force (fun z => p14 h z)
  have t14 : v a351 = false := force (fun z => p6 h z)
  have t15 : v a557 = true := force (fun z => p51 h z)
  have t16 : v a221 = false := force (fun z => p40 h z)
  have t17 : v a442 = true := force (fun z => p3 h z)
  have t18 : v a551 = false := force (fun z => s35750 h z)
  have t19 : v a516 = false := force (fun z => p49 h z)
  have t20 : v a247 = true := force (fun z => p56 h z)
  have t21 : v a296 = false := force (fun z => p5 h z)
  have t22 : v a882 = true := force (fun z => s34953 h t12 x1 z)
  have t23 : v a762 = false := force (fun z => s34945 h t22 z)
  have t24 : v a467 = true := force (fun z => s34982 h z t18 t23)
  have t25 : v a553 = false := force (fun z => s18333 h t3 t24 z)
  have t26 : v a1019 = true := force (fun z => s35561 h t4 t7 t25 z)
  have t27 : v a659 = false := force (fun z => s35520 h z t26)
  have t28 : v a525 = false := force (fun z => s35526 h z t27)
  have t29 : v a785 = true := force (fun z => s35638 h t7 t25 z)
  have t30 : v a905 = false := force (fun z => s35622 h z t29)
  have t31 : v a400 = false := force (fun z => s18163 h x2 z t24)
  have t32 : v a863 = true := force (fun z => s33873 h t2 x1 z)
  have t33 : v a743 = false := force (fun z => s33837 h t32 z)
  have t34 : v a209 = false := force (fun z => s31215 h z x2 t0)
  have t35 : v a198 = false := force (fun z => s6553 h t1 z t34)
  have t36 : v a406 = false := force (fun z => p81 h z x2 x1 x0)
  have t37 : v a542 = true := force (fun z => s34978 h x0 z t23)
  have t38 : v a405 = false := force (fun z => s12210 h z t36 t5)
  have t39 : v a223 = false := force (fun z => s7603 h t16 z t36)
  have t40 : v a240 = false := force (fun z => s7605 h t16 z t36)
  have t41 : v a17 = true := force (fun z => s27260 h z t16 t36 t8)
  have t42 : v a287 = true := force (fun z => s31320 h t35 z t36 t6)
  have t43 : v a482 = true := force (fun z => s24863 h t16 t38 z t28)
  have t44 : v a421 = true := force (fun z => s24944 h t39 z t7 t18)
  have t45 : v a110 = true := force (fun z => s27233 h t9 z t40 t8)
  have t46 : v a29 = false := force (fun z => s27047 h z t42 t10)
  have t47 : v a120 = false := force (fun z => s29409 h z t42 t11)
  have t48 : v a883 = true := force (fun z => s35012 h t12 t43 z)
  have t49 : v a581 = true := force (fun z => s29394 h t45 z)
  have t50 : v a763 = false := force (fun z => s35003 h t48 z)
  have t51 : v a941 = false := force (fun z => s29393 h t49 z)
  have t52 : v a119 = true := force (fun z => s29426 h z t13 t14 t51)
  have t53 : v a560 = true := force (fun z => p100 h z t47 t37 t36 t31 t24 x3 x4)
  have t54 : v a538 = false := force (fun z => s35647 h z t53 t30)
  have t55 : v a390 = false := force (fun z => s18466 h z t15 t53)
  have t56 : v a545 = false := force (fun z => s18927 h z t15 t53)
  have t57 : v a487 = true := force (fun z => s24876 h t16 t36 z t54)
  have t58 : v a382 = true := force (fun z => s33900 h z t56 t33)
  have t59 : v a463 = true := force (fun z => s34980 h z t56 t23)
  have t60 : v a459 = true := force (fun z => s12966 h t17 z t57)
  have t61 : v a280 = false := force (fun z => s16253 h t52 z t58)
  have t62 : v a399 = false := force (fun z => s18159 h x2 z t59)
  have t63 : v a958 = true := force (fun z => p101 h z t62 t61 t59 t53 t52 t50 t41 t37 x0)
  have t64 : v a598 = false := force (fun z => s31422 h z t63)
  have t65 : v a249 = false := force (fun z => s31428 h z t64)
  have t66 : v a20 = true := force (fun z => s20600 h z t65 t19 t18)
  have t67 : v a111 = true := force (fun z => s22602 h z t65 t19 t18)
  have t68 : v a809 = true := force (fun z => s27197 h t66 t20 z)
  have t69 : v a19 = true := force (fun z => s1067 h z t66 x4)
  have t70 : v a823 = true := force (fun z => s29506 h t67 t20 z)
  have t71 : v a689 = false := force (fun z => s27163 h t68 z)
  have t72 : v a567 = true := force (fun z => s27022 h t69 z)
  have t73 : v a703 = false := force (fun z => s29487 h t70 z)
  have t74 : v a289 = true := force (fun z => s27202 h t46 z t71)
  have t75 : v a927 = false := force (fun z => s27020 h t72 z)
  have t76 : v a850 = true := force (fun z => s32753 h t74 t44 z)
  have t77 : v a730 = false := force (fun z => s32726 h t76 z)
  have t78 : v a299 = true := force (fun z => s32764 h z x0 t77)
  have t79 : v a121 = false := force (fun z => s16334 h z t78 t59)
  have t80 : v a298 = true := force (fun z => s29513 h t79 z t73)
  have t81 : v a2 = true := force (fun z => s27063 h z t79 t21 t75)
  have t82 : v a852 = true := force (fun z => s32979 h t80 t60 z)
  have t83 : v a282 = false := force (fun z => s14646 h t81 t52 z)
  have t84 : v a732 = false := force (fun z => s32934 h t82 z)
  exact s32960 h t83 t55 t84
theorem p103 (h : Rules v units) : v a481 = true → v a341 = true → v a523 = false → v a239 = false → False := by
  intro x0 x1 x2 x3
  have t0 : v a457 = true := force (fun z => p47 h z)
  have t1 : v a513 = false := force (fun z => p70 h z)
  have t2 : v a441 = true := force (fun z => s35745 h z)
  have t3 : v a352 = true := force (fun z => s35751 h z)
  have t4 : v a505 = false := force (fun z => p0 h z)
  have t5 : v a551 = false := force (fun z => s35750 h z)
  have t6 : v a442 = true := force (fun z => p3 h z)
  have t7 : v a353 = true := force (fun z => p9 h z)
  have t8 : v a221 = false := force (fun z => p40 h z)
  have t9 : v a485 = true := force (fun z => s35752 h z)
  have t10 : v a360 = true := force (fun z => p8 h z)
  have t11 : v a398 = false := force (fun z => s18153 h x1 z t0)
  have t12 : v a478 = true := force (fun z => s13619 h z x0 t1)
  have t13 : v a511 = false := force (fun z => s18347 h t10 t12 z)
  have t14 : v a450 = true := force (fun z => s12894 h t2 z t12)
  have t15 : v a354 = true := force (fun z => s11036 h t3 z t14)
  have t16 : v a462 = true := force (fun z => p102 h z x0 x1 x2 x3)
  have t17 : v a541 = false := force (fun z => s18321 h t15 t16 z)
  have t18 : v a526 = true := force (fun z => s26909 h t4 z t17 t5)
  have t19 : v a248 = true := force (fun z => s25185 h z t13 t17 t5)
  have t20 : v a484 = false := force (fun z => s18698 h t6 z t18)
  have t21 : v a456 = false := force (fun z => s18306 h t7 z t18)
  have t22 : v a597 = true := force (fun z => s31342 h t19 z)
  have t23 : v a750 = true := force (fun z => s34382 h t11 t21 z)
  have t24 : v a957 = false := force (fun z => s31336 h t22 z)
  have t25 : v a870 = false := force (fun z => s34371 h z t23)
  have t26 : v a406 = true := force (fun z => s31415 h t8 z t20 t24)
  have t27 : v a405 = false := force (fun z => s34383 h z t12 t25)
  have t28 : v a342 = false := force (fun z => s18181 h z t26 t9)
  exact s10677 h t28 t10 t27
theorem p104 (h : Rules v units) : v a341 = true → v a523 = false → v a239 = false → False := by
  intro x0 x1 x2
  have t0 : v a449 = true := force (fun z => p4 h z)
  have t1 : v a457 = true := force (fun z => p47 h z)
  have t2 : v a833 = false := force (fun z => p35 h z)
  have t3 : v a956 = false := force (fun z => p73 h z)
  have t4 : v a200 = false := force (fun z => p29 h z)
  have t5 : v a221 = false := force (fun z => p40 h z)
  have t6 : v a557 = true := force (fun z => p51 h z)
  have t7 : v a1 = false := force (fun z => p95 h z)
  have t8 : v a477 = true := force (fun z => s35746 h z)
  have t9 : v a247 = true := force (fun z => p56 h z)
  have t10 : v a276 = false := force (fun z => p14 h z)
  have t11 : v a351 = false := force (fun z => p6 h z)
  have t12 : v a368 = true := force (fun z => p10 h z)
  have t13 : v a197 = false := force (fun z => s35749 h z)
  have t14 : v a513 = false := force (fun z => p70 h z)
  have t15 : v a352 = true := force (fun z => s35751 h z)
  have t16 : v a479 = true := force (fun z => p41 h z)
  have t17 : v a353 = true := force (fun z => p9 h z)
  have t18 : v a551 = false := force (fun z => s35750 h z)
  have t19 : v a505 = false := force (fun z => p0 h z)
  have t20 : v a531 = false := force (fun z => p42 h z)
  have t21 : v a397 = false := force (fun z => s18145 h x0 z t0)
  have t22 : v a398 = false := force (fun z => s18153 h x0 z t1)
  have t23 : v a209 = false := force (fun z => s31215 h z x0 t2)
  have t24 : v a275 = false := force (fun z => s8844 h z t10 x0)
  have t25 : v a198 = false := force (fun z => s6553 h t13 z t23)
  have t26 : v a286 = true := force (fun z => s31319 h t25 z t22 t3)
  have t27 : v a481 = false := force (fun z => p103 h z x0 x1 x2)
  have t28 : v a19 = true := force (fun z => s20537 h z x2 t27 x1)
  have t29 : v a110 = true := force (fun z => s22539 h z x2 t27 x1)
  have t30 : v a305 = true := force (fun z => s24321 h t4 z t27 x1)
  have t31 : v a560 = true := force (fun z => s25129 h x2 t27 x1 z)
  have t32 : v a251 = false := force (fun z => s8205 h x2 z t27)
  have t33 : v a405 = true := force (fun z => s24861 h t5 z t27 x1)
  have t34 : v a567 = true := force (fun z => s27022 h t28 z)
  have t35 : v a581 = true := force (fun z => s29394 h t29 z)
  have t36 : v a850 = true := force (fun z => s32765 h t30 t16 z)
  have t37 : v a390 = false := force (fun z => s18466 h z t6 t31)
  have t38 : v a545 = false := force (fun z => s18927 h z t6 t31)
  have t39 : v a111 = true := force (fun z => s19177 h t7 z t32 x1)
  have t40 : v a287 = false := force (fun z => s17843 h z t33 t8)
  have t41 : v a342 = false := force (fun z => s18173 h z t33 t8)
  have t42 : v a871 = true := force (fun z => s34408 h t33 t16 z)
  have t43 : v a927 = false := force (fun z => s27020 h t34 z)
  have t44 : v a941 = false := force (fun z => s29393 h t35 z)
  have t45 : v a730 = false := force (fun z => s32726 h t36 z)
  have t46 : v a823 = true := force (fun z => s29506 h t39 t9 z)
  have t47 : v a411 = true := force (fun z => s23949 h t13 t24 t41 z)
  have t48 : v a410 = true := force (fun z => s23948 h t13 t24 t41 z)
  have t49 : v a751 = false := force (fun z => s34393 h t42 z)
  have t50 : v a28 = true := force (fun z => s27074 h z t10 t11 t43)
  have t51 : v a119 = true := force (fun z => s29426 h z t10 t11 t44)
  have t52 : v a703 = false := force (fun z => s29487 h t46 z)
  have t53 : v a634 = true := force (fun z => s34577 h t47 z)
  have t54 : v a633 = true := force (fun z => s34491 h t48 z)
  have t55 : v a278 = false := force (fun z => s15238 h t50 z t12)
  have t56 : v a994 = false := force (fun z => s34575 h t53 z)
  have t57 : v a993 = false := force (fun z => s34489 h t54 z)
  have t58 : v a369 = true := force (fun z => s24051 h t13 t55 z t14)
  have t59 : v a453 = true := force (fun z => s34650 h t21 z x1 t56)
  have t60 : v a450 = true := force (fun z => s34545 h t21 z t14 t57)
  have t61 : v a354 = true := force (fun z => s11034 h t15 z t58)
  have t62 : v a863 = true := force (fun z => s33863 h t15 t59 z)
  have t63 : v a511 = false := force (fun z => s18291 h t15 t60 z)
  have t64 : v a743 = false := force (fun z => s33837 h t62 z)
  have t65 : v a478 = true := force (fun z => s13603 h z t16 t63)
  have t66 : v a382 = true := force (fun z => s33900 h z t38 t64)
  have t67 : v a870 = true := force (fun z => s34383 h t33 t65 z)
  have t68 : v a280 = false := force (fun z => s15252 h t50 z t66)
  have t69 : v a750 = false := force (fun z => s34371 h t67 z)
  have t70 : v a381 = true := force (fun z => s32746 h t68 z t45)
  have t71 : v a456 = true := force (fun z => s34382 h t22 z t69)
  have t72 : v a526 = false := force (fun z => s18306 h t17 t71 z)
  have t73 : v a541 = true := force (fun z => s26909 h t19 t72 z t18)
  have t74 : v a462 = false := force (fun z => s18321 h t61 z t73)
  have t75 : v a553 = false := force (fun z => s18454 h t70 t73 z)
  have t76 : v a299 = true := force (fun z => s32764 h z t74 t45)
  have t77 : v a399 = true := force (fun z => s34407 h z t74 t49)
  have t78 : v a785 = true := force (fun z => s35638 h t20 t75 z)
  have t79 : v a120 = false := force (fun z => s16270 h z t26 t77)
  have t80 : v a905 = false := force (fun z => s35622 h z t78)
  have t81 : v a2 = true := force (fun z => s27062 h z t79 t40 t43)
  have t82 : v a538 = false := force (fun z => s35647 h z t31 t80)
  have t83 : v a121 = false := force (fun z => s14663 h t81 z t76)
  have t84 : v a282 = false := force (fun z => s14646 h t81 t51 z)
  have t85 : v a459 = true := force (fun z => s34654 h t22 z t82 t56)
  have t86 : v a298 = true := force (fun z => s29513 h t83 z t52)
  have t87 : v a732 = true := force (fun z => s32960 h t84 t37 z)
  have t88 : v a852 = true := force (fun z => s32979 h t86 t85 z)
  exact s32934 h t88 t87
theorem p105 (h : Rules v units) : v a345 = true → v a346 = false → v a275 = true → False := by
  intro x0 x1 x2
  have t0 : v a107 = true := force (fun z => p96 h z)
  have t1 : v a276 = false := force (fun z => p14 h z)
  have t2 : v a351 = false := force (fun z => p6 h z)
  have t3 : v a485 = true := force (fun z => s35752 h z)
  have t4 : v a929 = false := force (fun z => p71 h z)
  have t5 : v a1 = false := force (fun z => p95 h z)
  have t6 : v a209 = false := force (fun z => s15996 h t0 z x0)
  have t7 : v a119 = false := force (fun z => s16216 h z x2 x0)
  have t8 : v a718 = true := force (fun z => s31446 h t6 x1 z)
  have t9 : v a941 = true := force (fun z => s29426 h t7 t1 t2 z)
  have t10 : v a838 = false := force (fun z => s31421 h z t8)
  have t11 : v a581 = false := force (fun z => s29393 h z t9)
  have t12 : v a240 = false := force (fun z => s31477 h z t3 t10)
  have t13 : v a110 = false := force (fun z => s29394 h z t11)
  exact s27233 h t5 t13 t12 t4
theorem p106 (h : Rules v units) : v a347 = true → v a346 = false → v a275 = true → False := by
  intro x0 x1 x2
  have t0 : v a107 = true := force (fun z => p96 h z)
  have t1 : v a276 = false := force (fun z => p14 h z)
  have t2 : v a351 = false := force (fun z => p6 h z)
  have t3 : v a485 = true := force (fun z => s35752 h z)
  have t4 : v a929 = false := force (fun z => p71 h z)
  have t5 : v a1 = false := force (fun z => p95 h z)
  have t6 : v a209 = false := force (fun z => s15998 h t0 z x0)
  have t7 : v a119 = false := force (fun z => s16218 h z x2 x0)
  have t8 : v a718 = true := force (fun z => s31446 h t6 x1 z)
  have t9 : v a941 = true := force (fun z => s29426 h t7 t1 t2 z)
  have t10 : v a838 = false := force (fun z => s31421 h z t8)
  have t11 : v a581 = false := force (fun z => s29393 h z t9)
  have t12 : v a240 = false := force (fun z => s31477 h z t3 t10)
  have t13 : v a110 = false := force (fun z => s29394 h z t11)
  exact s27233 h t5 t13 t12 t4
theorem p107 (h : Rules v units) : v a110 = false → v a548 = false → v a930 = false → v a560 = false → v a215 = false → v a239 = false → False := by
  intro x0 x1 x2 x3 x4 x5
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a532 = false := force (fun z => p43 h z)
  have t2 : v a929 = false := force (fun z => p71 h z)
  have t3 : v a1 = false := force (fun z => p95 h z)
  have t4 : v a485 = true := force (fun z => s35752 h z)
  have t5 : v a197 = false := force (fun z => s35749 h z)
  have t6 : v a554 = true := force (fun z => s26922 h t0 t1 z x3)
  have t7 : v a240 = true := force (fun z => s27233 h t3 x0 z t2)
  have t8 : v a483 = true := force (fun z => s19137 h t3 x0 x5 z)
  have t9 : v a241 = true := force (fun z => s27372 h t3 x0 z x2)
  have t10 : v a838 = true := force (fun z => s31477 h t7 t4 z)
  have t11 : v a652 = true := force (fun z => s35353 h t8 z)
  have t12 : v a718 = false := force (fun z => s31421 h t10 z)
  have t13 : v a1012 = false := force (fun z => s35352 h t11 z)
  have t14 : v a281 = true := force (fun z => s31432 h t5 z t12)
  have t15 : v a492 = true := force (fun z => s35432 h z x1 x3 t13)
  have t16 : v a387 = false := force (fun z => s17800 h t14 z t6)
  have t17 : v a840 = true := force (fun z => s31786 h t9 t15 z)
  have t18 : v a720 = true := force (fun z => s31753 h x4 t16 z)
  exact s31710 h t17 t18
theorem p108 (h : Rules v units) : v a481 = true → v a341 = false → v a239 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a396 = false := force (fun z => p7 h z)
  have t2 : v a513 = false := force (fun z => p70 h z)
  have t3 : v a360 = true := force (fun z => p8 h z)
  have t4 : v a441 = true := force (fun z => s35745 h z)
  have t5 : v a352 = true := force (fun z => s35751 h z)
  have t6 : v a107 = true := force (fun z => p96 h z)
  have t7 : v a355 = true := force (fun z => p61 h z)
  have t8 : v a531 = false := force (fun z => p42 h z)
  have t9 : v a741 = false := force (fun z => p60 h z)
  have t10 : v a557 = true := force (fun z => p51 h z)
  have t11 : v a532 = false := force (fun z => p43 h z)
  have t12 : v a506 = false := force (fun z => p1 h z)
  have t13 : v a505 = false := force (fun z => p0 h z)
  have t14 : v a551 = false := force (fun z => s35750 h z)
  have t15 : v a442 = true := force (fun z => p3 h z)
  have t16 : v a353 = true := force (fun z => p9 h z)
  have t17 : v a199 = false := force (fun z => p21 h z)
  have t18 : v a457 = true := force (fun z => p47 h z)
  have t19 : v a485 = true := force (fun z => s35752 h z)
  have t20 : v a276 = false := force (fun z => p14 h z)
  have t21 : v a351 = false := force (fun z => p6 h z)
  have t22 : v a296 = false := force (fun z => p5 h z)
  have t23 : v a342 = false := force (fun z => s10601 h x1 z t21)
  have t24 : v a405 = true := force (fun z => s10677 h t23 t3 z)
  have t25 : v a275 = true := force (fun z => s23934 h t0 z x1 t1)
  have t26 : v a478 = true := force (fun z => s13619 h z x0 t2)
  have t27 : v a863 = true := force (fun z => s33873 h t3 x0 z)
  have t28 : v a882 = true := force (fun z => s34953 h t4 x0 z)
  have t29 : v a873 = true := force (fun z => s34509 h t24 x0 z)
  have t30 : v a511 = false := force (fun z => s18347 h t3 t26 z)
  have t31 : v a450 = true := force (fun z => s12894 h t4 z t26)
  have t32 : v a743 = false := force (fun z => s33837 h t27 z)
  have t33 : v a762 = false := force (fun z => s34945 h t28 z)
  have t34 : v a753 = false := force (fun z => s34488 h t29 z)
  have t35 : v a354 = true := force (fun z => s11036 h t5 z t31)
  have t36 : v a386 = true := force (fun z => s33902 h z t14 t32)
  have t37 : v a467 = true := force (fun z => s34982 h z t14 t33)
  have t38 : v a431 = true := force (fun z => s34538 h z t14 t34)
  have t39 : v a215 = false := force (fun z => s16037 h t6 z t36)
  have t40 : v a552 = false := force (fun z => s18332 h t7 t37 z)
  have t41 : v a346 = false := force (fun z => s17677 h t25 z t38)
  have t42 : v a784 = true := force (fun z => s35613 h t8 t40 z)
  have t43 : v a904 = false := force (fun z => s35600 h z t42)
  have t44 : v a345 = false := force (fun z => p105 h z t41 t25)
  have t45 : v a426 = true := force (fun z => s33710 h t44 z t9)
  have t46 : v a347 = false := force (fun z => p106 h z t41 t25)
  have t47 : v a435 = true := force (fun z => s33860 h t46 z t32)
  have t48 : v a560 = false := force (fun z => s18676 h t47 t10 z)
  have t49 : v a554 = true := force (fun z => s26922 h t12 t11 z t48)
  have t50 : v a542 = false := force (fun z => s18665 h t45 z t49)
  have t51 : v a462 = true := force (fun z => s34978 h z t50 t33)
  have t52 : v a541 = false := force (fun z => s18321 h t35 t51 z)
  have t53 : v a526 = true := force (fun z => s26909 h t13 z t52 t14)
  have t54 : v a79 = true := force (fun z => s21896 h z t30 t52 t14)
  have t55 : v a248 = true := force (fun z => s25185 h z t30 t52 t14)
  have t56 : v a484 = false := force (fun z => s18698 h t15 z t53)
  have t57 : v a456 = false := force (fun z => s18306 h t16 z t53)
  have t58 : v a570 = true := force (fun z => s27294 h t54 z)
  have t59 : v a597 = true := force (fun z => s31342 h t55 z)
  have t60 : v a528 = true := force (fun z => s34972 h t57 z t33)
  have t61 : v a930 = false := force (fun z => s27286 h t58 z)
  have t62 : v a957 = false := force (fun z => s31336 h t59 z)
  have t63 : v a548 = false := force (fun z => s35610 h t60 z t43)
  have t64 : v a298 = true := force (fun z => s31397 h t17 z t57 t62)
  have t65 : v a121 = false := force (fun z => s16328 h z t64 t18)
  have t66 : v a110 = true := force (fun z => p107 h z t63 t61 t48 t39 x2)
  have t67 : v a240 = false := force (fun z => s16136 h t66 z t19)
  have t68 : v a581 = true := force (fun z => s29394 h t66 z)
  have t69 : v a19 = true := force (fun z => s27415 h z t67 t56 t61)
  have t70 : v a941 = false := force (fun z => s29393 h t68 z)
  have t71 : v a567 = true := force (fun z => s27022 h t69 z)
  have t72 : v a119 = true := force (fun z => s29426 h z t20 t21 t70)
  have t73 : v a927 = false := force (fun z => s27020 h t71 z)
  have t74 : v a2 = false := force (fun z => s14639 h z t72 t25)
  exact s27063 h t74 t65 t22 t73
theorem p109 (h : Rules v units) : v a523 = false → v a239 = false → False := by
  intro x0 x1
  have t0 : v a199 = false := force (fun z => p21 h z)
  have t1 : v a352 = true := force (fun z => s35751 h z)
  have t2 : v a449 = true := force (fun z => p4 h z)
  have t3 : v a296 = false := force (fun z => p5 h z)
  have t4 : v a351 = false := force (fun z => p6 h z)
  have t5 : v a276 = false := force (fun z => p14 h z)
  have t6 : v a557 = true := force (fun z => p51 h z)
  have t7 : v a197 = false := force (fun z => s35749 h z)
  have t8 : v a396 = false := force (fun z => p7 h z)
  have t9 : v a341 = false := force (fun z => p104 h z x0 x1)
  have t10 : v a275 = true := force (fun z => s23934 h t7 z t9 t8)
  have t11 : v a481 = false := force (fun z => p108 h z t9 x1)
  have t12 : v a19 = true := force (fun z => s20537 h z x1 t11 x0)
  have t13 : v a110 = true := force (fun z => s22539 h z x1 t11 x0)
  have t14 : v a560 = true := force (fun z => s25129 h x1 t11 x0 z)
  have t15 : v a567 = true := force (fun z => s27022 h t12 z)
  have t16 : v a581 = true := force (fun z => s29394 h t13 z)
  have t17 : v a435 = false := force (fun z => s18676 h z t6 t14)
  have t18 : v a927 = false := force (fun z => s27020 h t15 z)
  have t19 : v a941 = false := force (fun z => s29393 h t16 z)
  have t20 : v a28 = true := force (fun z => s27074 h z t5 t4 t18)
  have t21 : v a119 = true := force (fun z => s29426 h z t5 t4 t19)
  have t22 : v a347 = false := force (fun z => s15217 h t20 t10 z)
  have t23 : v a2 = false := force (fun z => s14639 h z t21 t10)
  have t24 : v a743 = true := force (fun z => s33860 h t22 t17 z)
  have t25 : v a121 = true := force (fun z => s27063 h t23 z t3 t18)
  have t26 : v a863 = false := force (fun z => s33837 h z t24)
  have t27 : v a297 = false := force (fun z => s16320 h t25 z t2)
  have t28 : v a453 = false := force (fun z => s33863 h t1 z t26)
  exact s24265 h t0 t27 t28 x0
theorem p110 (h : Rules v units) : v a342 = false → v a559 = false → v a341 = true → v a453 = false → False := by
  intro x0 x1 x2 x3
  have t0 : v a449 = true := force (fun z => p4 h z)
  have t1 : v a457 = true := force (fun z => p47 h z)
  have t2 : v a276 = false := force (fun z => p14 h z)
  have t3 : v a197 = false := force (fun z => s35749 h z)
  have t4 : v a535 = false := force (fun z => p50 h z)
  have t5 : v a353 = true := force (fun z => p9 h z)
  have t6 : v a507 = false := force (fun z => p2 h z)
  have t7 : v a275 = false := force (fun z => s8844 h z t2 x2)
  have t8 : v a398 = false := force (fun z => s18153 h x2 z t1)
  have t9 : v a397 = false := force (fun z => s18145 h x2 z t0)
  have t10 : v a412 = true := force (fun z => s23950 h t3 t7 x0 z)
  have t11 : v a410 = true := force (fun z => s23948 h t3 t7 x0 z)
  have t12 : v a635 = true := force (fun z => s34699 h t10 z)
  have t13 : v a633 = true := force (fun z => s34491 h t11 z)
  have t14 : v a995 = false := force (fun z => s34697 h t12 z)
  have t15 : v a993 = false := force (fun z => s34489 h t13 z)
  have t16 : v a524 = true := force (fun z => s34790 h t9 x3 z t14)
  have t17 : v a458 = true := force (fun z => s34550 h t8 z t4 t15)
  have t18 : v a659 = true := force (fun z => s35525 h t16 z)
  have t19 : v a536 = false := force (fun z => s18316 h t5 t17 z)
  have t20 : v a1019 = false := force (fun z => s35520 h t18 z)
  exact s35565 h t6 t19 x1 t20
theorem p111 (h : Rules v units) : v a559 = false → v a341 = true → v a523 = true → False := by
  intro x0 x1 x2
  have t0 : v a352 = true := force (fun z => s35751 h z)
  have t1 : v a360 = true := force (fun z => p8 h z)
  have t2 : v a477 = true := force (fun z => s35746 h z)
  have t3 : v a485 = true := force (fun z => s35752 h z)
  have t4 : v a535 = false := force (fun z => p50 h z)
  have t5 : v a221 = false := force (fun z => p40 h z)
  have t6 : v a361 = true := force (fun z => p15 h z)
  have t7 : v a507 = false := force (fun z => p2 h z)
  have t8 : v a481 = false := force (fun z => s18359 h t1 z x2)
  have t9 : v a453 = false := force (fun z => s18303 h t0 z x2)
  have t10 : v a342 = true := force (fun z => p110 h z x0 x1 t9)
  have t11 : v a405 = false := force (fun z => s18173 h t10 z t2)
  have t12 : v a406 = false := force (fun z => s18181 h t10 z t3)
  have t13 : v a524 = true := force (fun z => s24862 h t5 t11 t8 z)
  have t14 : v a486 = true := force (fun z => s24873 h t5 t12 z t4)
  have t15 : v a659 = true := force (fun z => s35525 h t13 z)
  have t16 : v a536 = false := force (fun z => s18372 h t6 t14 z)
  have t17 : v a1019 = false := force (fun z => s35520 h t15 z)
  exact s35565 h t7 t16 x0 t17
theorem p112 (h : Rules v units) : v a342 = false → v a870 = false → v a275 = false → v a397 = false → False := by
  intro x0 x1 x2 x3
  have t0 : v a360 = true := force (fun z => p8 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  have t2 : v a479 = true := force (fun z => p41 h z)
  have t3 : v a352 = true := force (fun z => s35751 h z)
  have t4 : v a513 = false := force (fun z => p70 h z)
  have t5 : v a405 = true := force (fun z => s10677 h x0 t0 z)
  have t6 : v a410 = true := force (fun z => s23948 h t1 x2 x0 z)
  have t7 : v a478 = false := force (fun z => s34383 h t5 z x1)
  have t8 : v a633 = true := force (fun z => s34491 h t6 z)
  have t9 : v a511 = true := force (fun z => s13603 h t7 t2 z)
  have t10 : v a993 = false := force (fun z => s34489 h t8 z)
  have t11 : v a450 = false := force (fun z => s18291 h t3 z t9)
  exact s34545 h x3 t11 t4 t10
theorem p113 (h : Rules v units) : v a341 = true → v a523 = true → False := by
  intro x0 x1
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a531 = false := force (fun z => p42 h z)
  have t2 : v a449 = true := force (fun z => p4 h z)
  have t3 : v a457 = true := force (fun z => p47 h z)
  have t4 : v a276 = false := force (fun z => p14 h z)
  have t5 : v a505 = false := force (fun z => p0 h z)
  have t6 : v a442 = true := force (fun z => p3 h z)
  have t7 : v a353 = true := force (fun z => p9 h z)
  have t8 : v a477 = true := force (fun z => s35746 h z)
  have t9 : v a485 = true := force (fun z => s35752 h z)
  have t10 : v a513 = false := force (fun z => p70 h z)
  have t11 : v a221 = false := force (fun z => p40 h z)
  have t12 : v a360 = true := force (fun z => p8 h z)
  have t13 : v a551 = false := force (fun z => s35750 h z)
  have t14 : v a658 = true := force (fun z => s35488 h x1 z)
  have t15 : v a1018 = false := force (fun z => s35483 h t14 z)
  have t16 : v a552 = true := force (fun z => s35512 h t0 t1 z t15)
  have t17 : v a397 = false := force (fun z => s18145 h x0 z t2)
  have t18 : v a398 = false := force (fun z => s18153 h x0 z t3)
  have t19 : v a275 = false := force (fun z => s8844 h z t4 x0)
  have t20 : v a559 = true := force (fun z => p111 h z x0 x1)
  have t21 : v a541 = false := force (fun z => s18925 h z t16 t20)
  have t22 : v a526 = true := force (fun z => s26909 h t5 z t21 t13)
  have t23 : v a484 = false := force (fun z => s18698 h t6 z t22)
  have t24 : v a456 = false := force (fun z => s18306 h t7 z t22)
  have t25 : v a750 = true := force (fun z => s34382 h t18 t24 z)
  have t26 : v a870 = false := force (fun z => s34371 h z t25)
  have t27 : v a342 = true := force (fun z => p112 h z t26 t19 t17)
  have t28 : v a405 = false := force (fun z => s18173 h t27 z t8)
  have t29 : v a406 = false := force (fun z => s18181 h t27 z t9)
  have t30 : v a478 = true := force (fun z => s24851 h t11 t28 z t10)
  have t31 : v a957 = true := force (fun z => s31415 h t11 t29 t23 z)
  have t32 : v a511 = false := force (fun z => s18347 h t12 t30 z)
  have t33 : v a597 = false := force (fun z => s31336 h z t31)
  have t34 : v a248 = true := force (fun z => s25185 h z t32 t21 t13)
  exact s31342 h t34 t33
theorem p114 (h : Rules v units) : v a511 = false → v a239 = false → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  have t1 : v a442 = true := force (fun z => p3 h z)
  have t2 : v a197 = false := force (fun z => s35749 h z)
  have t3 : v a396 = false := force (fun z => p7 h z)
  have t4 : v a360 = true := force (fun z => p8 h z)
  have t5 : v a1 = false := force (fun z => p95 h z)
  have t6 : v a351 = false := force (fun z => p6 h z)
  have t7 : v a276 = false := force (fun z => p14 h z)
  have t8 : v a741 = false := force (fun z => p60 h z)
  have t9 : v a506 = false := force (fun z => p1 h z)
  have t10 : v a531 = false := force (fun z => p42 h z)
  have t11 : v a505 = false := force (fun z => p0 h z)
  have t12 : v a353 = true := force (fun z => p9 h z)
  have t13 : v a551 = false := force (fun z => s35750 h z)
  have t14 : v a199 = false := force (fun z => p21 h z)
  have t15 : v a457 = true := force (fun z => p47 h z)
  have t16 : v a296 = false := force (fun z => p5 h z)
  have t17 : v a523 = true := force (fun z => p109 h z x1)
  have t18 : v a658 = true := force (fun z => s35488 h t17 z)
  have t19 : v a1018 = false := force (fun z => s35483 h t18 z)
  have t20 : v a552 = true := force (fun z => s35512 h t9 t10 z t19)
  have t21 : v a481 = false := force (fun z => s18359 h t4 z t17)
  have t22 : v a110 = true := force (fun z => s19135 h t5 z x1 t21)
  have t23 : v a581 = true := force (fun z => s29394 h t22 z)
  have t24 : v a941 = false := force (fun z => s29393 h t23 z)
  have t25 : v a119 = true := force (fun z => s29426 h z t7 t6 t24)
  have t26 : v a341 = false := force (fun z => p113 h z t17)
  have t27 : v a275 = true := force (fun z => s23934 h t2 z t26 t3)
  have t28 : v a345 = false := force (fun z => s16216 h t25 t27 z)
  have t29 : v a426 = true := force (fun z => s33710 h t28 z t8)
  have t30 : v a541 = false := force (fun z => s18663 h t29 z t20)
  have t31 : v a526 = true := force (fun z => s26909 h t11 z t30 t13)
  have t32 : v a456 = false := force (fun z => s18306 h t12 z t31)
  have t33 : v a484 = false := force (fun z => s18698 h t1 z t31)
  have t34 : v a2 = false := force (fun z => s14639 h z t25 t27)
  have t35 : v a240 = false := force (fun z => s16136 h t22 z t0)
  have t36 : v a79 = true := force (fun z => s21896 h z x0 t30 t13)
  have t37 : v a248 = true := force (fun z => s25185 h z x0 t30 t13)
  have t38 : v a570 = true := force (fun z => s27294 h t36 z)
  have t39 : v a597 = true := force (fun z => s31342 h t37 z)
  have t40 : v a930 = false := force (fun z => s27286 h t38 z)
  have t41 : v a957 = false := force (fun z => s31336 h t39 z)
  have t42 : v a19 = true := force (fun z => s27415 h z t35 t33 t40)
  have t43 : v a298 = true := force (fun z => s31397 h t14 z t32 t41)
  have t44 : v a567 = true := force (fun z => s27022 h t42 z)
  have t45 : v a121 = false := force (fun z => s16328 h z t43 t15)
  have t46 : v a927 = false := force (fun z => s27020 h t44 z)
  exact s27063 h t34 t45 t16 t46
theorem p115 (h : Rules v units) : v a239 = false → False := by
  intro x0
  have t0 : v a360 = true := force (fun z => p8 h z)
  have t1 : v a1 = false := force (fun z => p95 h z)
  have t2 : v a276 = false := force (fun z => p14 h z)
  have t3 : v a351 = false := force (fun z => p6 h z)
  have t4 : v a396 = false := force (fun z => p7 h z)
  have t5 : v a197 = false := force (fun z => s35749 h z)
  have t6 : v a441 = true := force (fun z => s35745 h z)
  have t7 : v a352 = true := force (fun z => s35751 h z)
  have t8 : v a513 = false := force (fun z => p70 h z)
  have t9 : v a199 = false := force (fun z => p21 h z)
  have t10 : v a449 = true := force (fun z => p4 h z)
  have t11 : v a296 = false := force (fun z => p5 h z)
  have t12 : v a523 = true := force (fun z => p109 h z x0)
  have t13 : v a481 = false := force (fun z => s18359 h t0 z t12)
  have t14 : v a110 = true := force (fun z => s19135 h t1 z x0 t13)
  have t15 : v a581 = true := force (fun z => s29394 h t14 z)
  have t16 : v a941 = false := force (fun z => s29393 h t15 z)
  have t17 : v a119 = true := force (fun z => s29426 h z t2 t3 t16)
  have t18 : v a341 = false := force (fun z => p113 h z t12)
  have t19 : v a275 = true := force (fun z => s23934 h t5 z t18 t4)
  have t20 : v a2 = false := force (fun z => s14639 h z t17 t19)
  have t21 : v a511 = true := force (fun z => p114 h z x0)
  have t22 : v a478 = false := force (fun z => s18683 h t6 z t21)
  have t23 : v a450 = false := force (fun z => s18291 h t7 z t21)
  have t24 : v a19 = true := force (fun z => s20527 h z x0 t22 t8)
  have t25 : v a297 = true := force (fun z => s24255 h t9 z t23 t8)
  have t26 : v a567 = true := force (fun z => s27022 h t24 z)
  have t27 : v a121 = false := force (fun z => s16320 h z t25 t10)
  have t28 : v a927 = false := force (fun z => s27020 h t26 z)
  exact s27063 h t20 t27 t11 t28
theorem p116 (h : Rules v units) : v a405 = false → False := by
  intro x0
  have t0 : v a239 = true := force (fun z => p115 h z)
  have t1 : v a221 = false := force (fun z => p40 h z)
  exact s7597 h t1 t0 x0
theorem p117 (h : Rules v units) : v a110 = true → False := by
  intro x0
  have t0 : v a239 = true := force (fun z => p115 h z)
  have t1 : v a477 = true := force (fun z => s35746 h z)
  exact s16128 h x0 t0 t1
theorem p118 (h : Rules v units) : v a836 = false → False := by
  intro x0
  have t0 : v a239 = true := force (fun z => p115 h z)
  have t1 : v a477 = true := force (fun z => s35746 h z)
  exact s31313 h t0 t1 x0
theorem p119 (h : Rules v units) : v a838 = false → False := by
  intro x0
  have t0 : v a239 = true := force (fun z => p115 h z)
  have t1 : v a479 = true := force (fun z => p41 h z)
  exact s31475 h t0 t1 x0
theorem p120 (h : Rules v units) : v a406 = false → False := by
  intro x0
  have t0 : v a405 = true := force (fun z => p116 h z)
  have t1 : v a413 = true := force (fun z => p57 h z)
  exact s12210 h t0 x0 t1
theorem p121 (h : Rules v units) : v a342 = true → False := by
  intro x0
  have t0 : v a405 = true := force (fun z => p116 h z)
  have t1 : v a477 = true := force (fun z => s35746 h z)
  exact s18173 h x0 t0 t1
theorem p122 (h : Rules v units) : v a716 = true → False := by
  intro x0
  have t0 : v a836 = true := force (fun z => p118 h z)
  exact s31277 h t0 x0
theorem p123 (h : Rules v units) : v a718 = true → False := by
  intro x0
  have t0 : v a838 = true := force (fun z => p119 h z)
  exact s31421 h t0 x0
theorem p124 (h : Rules v units) : v a421 = false → False := by
  intro x0
  have t0 : v a406 = true := force (fun z => p120 h z)
  have t1 : v a485 = true := force (fun z => s35752 h z)
  exact s12278 h t0 x0 t1
theorem p125 (h : Rules v units) : v a279 = false → False := by
  intro x0
  have t0 : v a716 = false := force (fun z => p122 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  exact s31286 h t1 x0 t0
theorem p126 (h : Rules v units) : v a281 = false → False := by
  intro x0
  have t0 : v a718 = false := force (fun z => p123 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  exact s31432 h t1 x0 t0
theorem p127 (h : Rules v units) : v a119 = true → False := by
  intro x0
  have t0 : v a279 = true := force (fun z => p125 h z)
  have t1 : v a376 = true := force (fun z => p48 h z)
  exact s16247 h x0 t0 t1
theorem p128 (h : Rules v units) : v a700 = false → False := by
  intro x0
  have t0 : v a119 = false := force (fun z => p127 h z)
  have t1 : v a276 = false := force (fun z => p14 h z)
  exact s29383 h t0 t1 x0
theorem p129 (h : Rules v units) : v a820 = true → False := by
  intro x0
  have t0 : v a700 = true := force (fun z => p128 h z)
  exact s29370 h x0 t0
theorem p130 (h : Rules v units) : v a341 = true → False := by
  intro x0
  have t0 : v a449 = true := force (fun z => p4 h z)
  have t1 : v a457 = true := force (fun z => p47 h z)
  have t2 : v a276 = false := force (fun z => p14 h z)
  have t3 : v a716 = false := force (fun z => p122 h z)
  have t4 : v a342 = false := force (fun z => p121 h z)
  have t5 : v a820 = false := force (fun z => p129 h z)
  have t6 : v a513 = false := force (fun z => p70 h z)
  have t7 : v a353 = true := force (fun z => p9 h z)
  have t8 : v a352 = true := force (fun z => s35751 h z)
  have t9 : v a505 = false := force (fun z => p0 h z)
  have t10 : v a479 = true := force (fun z => p41 h z)
  have t11 : v a406 = true := force (fun z => p120 h z)
  have t12 : v a551 = false := force (fun z => s35750 h z)
  have t13 : v a239 = true := force (fun z => p115 h z)
  have t14 : v a197 = false := force (fun z => s35749 h z)
  have t15 : v a718 = false := force (fun z => p123 h z)
  have t16 : v a107 = true := force (fun z => p96 h z)
  have t17 : v a557 = true := force (fun z => p51 h z)
  have t18 : v a532 = false := force (fun z => p43 h z)
  have t19 : v a506 = false := force (fun z => p1 h z)
  have t20 : v a281 = true := force (fun z => p126 h z)
  have t21 : v a1 = false := force (fun z => p95 h z)
  have t22 : v a397 = false := force (fun z => s18145 h x0 z t0)
  have t23 : v a398 = false := force (fun z => s18153 h x0 z t1)
  have t24 : v a275 = false := force (fun z => s8844 h z t2 x0)
  have t25 : v a523 = false := force (fun z => p113 h x0 z)
  have t26 : v a220 = true := force (fun z => s31304 h z t23 t3)
  have t27 : v a412 = true := force (fun z => s23950 h t14 t24 t4 z)
  have t28 : v a411 = true := force (fun z => s23949 h t14 t24 t4 z)
  have t29 : v a410 = true := force (fun z => s23948 h t14 t24 t4 z)
  have t30 : v a870 = true := force (fun z => p112 h t4 z t24 t22)
  have t31 : v a108 = false := force (fun z => s29380 h z t26 t5)
  have t32 : v a635 = true := force (fun z => s34699 h t27 z)
  have t33 : v a634 = true := force (fun z => s34577 h t28 z)
  have t34 : v a633 = true := force (fun z => s34491 h t29 z)
  have t35 : v a750 = false := force (fun z => s34371 h t30 z)
  have t36 : v a995 = false := force (fun z => s34697 h t32 z)
  have t37 : v a994 = false := force (fun z => s34575 h t33 z)
  have t38 : v a993 = false := force (fun z => s34489 h t34 z)
  have t39 : v a456 = true := force (fun z => s34382 h t23 z t35)
  have t40 : v a453 = true := force (fun z => s34650 h t22 z t25 t37)
  have t41 : v a450 = true := force (fun z => s34545 h t22 z t6 t38)
  have t42 : v a526 = false := force (fun z => s18306 h t7 t39 z)
  have t43 : v a863 = true := force (fun z => s33863 h t8 t40 z)
  have t44 : v a511 = false := force (fun z => s18291 h t8 t41 z)
  have t45 : v a354 = true := force (fun z => s11036 h t8 z t41)
  have t46 : v a541 = true := force (fun z => s26909 h t9 t42 z t12)
  have t47 : v a743 = false := force (fun z => s33837 h t43 z)
  have t48 : v a478 = true := force (fun z => s13603 h z t10 t44)
  have t49 : v a481 = false := force (fun z => p86 h x0 t35 t45 z t11)
  have t50 : v a386 = true := force (fun z => s33902 h z t12 t47)
  have t51 : v a837 = true := force (fun z => s31380 h t13 t48 z)
  have t52 : v a215 = false := force (fun z => s16037 h t16 z t50)
  have t53 : v a717 = false := force (fun z => s31335 h t51 z)
  have t54 : v a280 = true := force (fun z => s31345 h t14 z t53)
  have t55 : v a381 = false := force (fun z => s17787 h t54 z t46)
  have t56 : v a214 = true := force (fun z => s31456 h z t55 t15)
  have t57 : v a382 = false := force (fun z => s16033 h t16 t56 z)
  have t58 : v a545 = true := force (fun z => s33900 h t57 z t47)
  have t59 : v a560 = false := force (fun z => s18927 h t58 t17 z)
  have t60 : v a554 = true := force (fun z => s26922 h t19 t18 z t59)
  have t61 : v a70 = true := force (fun z => s21840 h z t49 t25 t59)
  have t62 : v a417 = true := force (fun z => s34842 h z t25 t59 t36)
  have t63 : v a387 = false := force (fun z => s17800 h t20 z t60)
  have t64 : v a568 = true := force (fun z => s27085 h t61 z)
  have t65 : v a720 = true := force (fun z => s31753 h t52 t63 z)
  have t66 : v a928 = false := force (fun z => s27078 h t64 z)
  have t67 : v a840 = false := force (fun z => s31710 h z t65)
  have t68 : v a222 = true := force (fun z => s27130 h t21 t31 z t66)
  exact s31760 h t68 t62 t67
theorem p131 (h : Rules v units) : v a275 = false → False := by
  intro x0
  have t0 : v a341 = false := force (fun z => p130 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  have t2 : v a396 = false := force (fun z => p7 h z)
  exact s23934 h t1 x0 t0 t2
theorem p132 (h : Rules v units) : v a344 = true → False := by
  intro x0
  have t0 : v a275 = true := force (fun z => p131 h z)
  have t1 : v a421 = true := force (fun z => p124 h z)
  exact s17667 h t0 x0 t1
theorem p133 (h : Rules v units) : v a209 = false → False := by
  intro x0
  have t0 : v a344 = false := force (fun z => p132 h z)
  have t1 : v a716 = false := force (fun z => p122 h z)
  exact s31296 h x0 t0 t1
theorem p134 (h : Rules v units) : v a346 = true → False := by
  intro x0
  have t0 : v a209 = true := force (fun z => p133 h z)
  have t1 : v a107 = true := force (fun z => p96 h z)
  exact s15997 h t1 t0 x0
theorem p135 (h : Rules v units) : v a347 = true → False := by
  intro x0
  have t0 : v a209 = true := force (fun z => p133 h z)
  have t1 : v a107 = true := force (fun z => p96 h z)
  exact s15998 h t1 t0 x0
theorem p136 (h : Rules v units) : v a345 = true → False := by
  intro x0
  have t0 : v a209 = true := force (fun z => p133 h z)
  have t1 : v a107 = true := force (fun z => p96 h z)
  exact s15996 h t1 t0 x0
theorem p137 (h : Rules v units) : v a426 = false → False := by
  intro x0
  have t0 : v a345 = false := force (fun z => p136 h z)
  have t1 : v a741 = false := force (fun z => p60 h z)
  exact s33710 h t0 x0 t1
theorem p138 (h : Rules v units) : v a743 = false → v a381 = false → False := by
  intro x0 x1
  have t0 : v a347 = false := force (fun z => p135 h z)
  have t1 : v a557 = true := force (fun z => p51 h z)
  have t2 : v a426 = true := force (fun z => p137 h z)
  have t3 : v a532 = false := force (fun z => p43 h z)
  have t4 : v a506 = false := force (fun z => p1 h z)
  have t5 : v a435 = true := force (fun z => s33860 h t0 z x0)
  have t6 : v a542 = true := force (fun z => s33898 h x1 z x0)
  have t7 : v a560 = false := force (fun z => s18676 h t5 t1 z)
  have t8 : v a554 = false := force (fun z => s18665 h t2 t6 z)
  exact s26922 h t4 t3 t8 t7
theorem p139 (h : Rules v units) : v a541 = true → v a523 = false → False := by
  intro x0 x1
  have t0 : v a896 = false := force (fun z => p63 h z)
  have t1 : v a426 = true := force (fun z => p137 h z)
  have t2 : v a479 = true := force (fun z => p41 h z)
  have t3 : v a531 = false := force (fun z => p42 h z)
  have t4 : v a506 = false := force (fun z => p1 h z)
  have t5 : v a239 = true := force (fun z => p115 h z)
  have t6 : v a197 = false := force (fun z => s35749 h z)
  have t7 : v a15 = true := force (fun z => p27 h z)
  have t8 : v a352 = true := force (fun z => s35751 h z)
  have t9 : v a360 = true := force (fun z => p8 h z)
  have t10 : v a1004 = false := force (fun z => p39 h z)
  have t11 : v a557 = true := force (fun z => p51 h z)
  have t12 : v a110 = false := force (fun z => p117 h z)
  have t13 : v a1 = false := force (fun z => p95 h z)
  have t14 : v a279 = true := force (fun z => p125 h z)
  have t15 : v a213 = false := force (fun z => p97 h z)
  have t16 : v a511 = false := force (fun z => s35457 h z x0 t0)
  have t17 : v a290 = false := force (fun z => s17907 h z t1 x0)
  have t18 : v a553 = false := force (fun z => s18664 h t1 x0 z)
  have t19 : v a478 = true := force (fun z => s13603 h z t2 t16)
  have t20 : v a785 = true := force (fun z => s35638 h t3 t18 z)
  have t21 : v a1019 = true := force (fun z => s35561 h t4 t3 t18 z)
  have t22 : v a837 = true := force (fun z => s31380 h t5 t19 z)
  have t23 : v a905 = false := force (fun z => s35622 h z t20)
  have t24 : v a659 = false := force (fun z => s35520 h z t21)
  have t25 : v a717 = false := force (fun z => s31335 h t22 z)
  have t26 : v a525 = false := force (fun z => s35526 h z t24)
  have t27 : v a280 = true := force (fun z => s31345 h t6 z t25)
  have t28 : v a198 = true := force (fun z => s31347 h z t17 t25)
  have t29 : v a381 = false := force (fun z => s17787 h t27 z x0)
  have t30 : v a292 = false := force (fun z => s14942 h t7 t28 z)
  have t31 : v a743 = true := force (fun z => p138 h z t29)
  have t32 : v a863 = false := force (fun z => s33837 h z t31)
  have t33 : v a453 = false := force (fun z => s33863 h t8 z t32)
  have t34 : v a481 = false := force (fun z => s33873 h t9 z t32)
  have t35 : v a560 = true := force (fun z => s35190 h t33 x1 z t10)
  have t36 : v a482 = false := force (fun z => s13699 h t34 z x1)
  have t37 : v a435 = false := force (fun z => s18676 h z t11 t35)
  have t38 : v a538 = false := force (fun z => s35647 h z t35 t23)
  have t39 : v a504 = false := force (fun z => s13717 h t36 z t26)
  have t40 : v a732 = true := force (fun z => s32974 h t30 t37 z)
  have t41 : v a245 = true := force (fun z => s19158 h t13 t12 z t39)
  have t42 : v a852 = false := force (fun z => s32934 h z t40)
  have t43 : v a601 = true := force (fun z => s31938 h t41 z)
  have t44 : v a378 = false := force (fun z => s32953 h t14 z t42)
  have t45 : v a961 = false := force (fun z => s31933 h t43 z)
  exact s32129 h t15 t44 t38 t45
theorem p140 (h : Rules v units) : v a523 = false → False := by
  intro x0
  have t0 : v a551 = false := force (fun z => s35750 h z)
  have t1 : v a505 = false := force (fun z => p0 h z)
  have t2 : v a279 = true := force (fun z => p125 h z)
  have t3 : v a239 = true := force (fun z => p115 h z)
  have t4 : v a479 = true := force (fun z => p41 h z)
  have t5 : v a352 = true := force (fun z => s35751 h z)
  have t6 : v a1003 = false := force (fun z => p38 h z)
  have t7 : v a513 = false := force (fun z => p70 h z)
  have t8 : v a110 = false := force (fun z => p117 h z)
  have t9 : v a1 = false := force (fun z => p95 h z)
  have t10 : v a1004 = false := force (fun z => p39 h z)
  have t11 : v a213 = false := force (fun z => p97 h z)
  have t12 : v a541 = false := force (fun z => p139 h z x0)
  have t13 : v a526 = true := force (fun z => s26909 h t1 z t12 t0)
  have t14 : v a375 = false := force (fun z => s17772 h t2 z t13)
  have t15 : v a717 = true := force (fun z => s31365 h t11 t14 z)
  have t16 : v a837 = false := force (fun z => s31335 h z t15)
  have t17 : v a478 = false := force (fun z => s31380 h t3 z t16)
  have t18 : v a511 = true := force (fun z => s13603 h t17 t4 z)
  have t19 : v a481 = false := force (fun z => s13619 h t17 z t7)
  have t20 : v a450 = false := force (fun z => s18291 h t5 z t18)
  have t21 : v a502 = false := force (fun z => s13701 h t19 z x0)
  have t22 : v a453 = false := force (fun z => s13171 h t20 z t7)
  have t23 : v a548 = true := force (fun z => s35075 h t20 t7 z t6)
  have t24 : v a244 = true := force (fun z => s19156 h t9 t8 z t21)
  have t25 : v a560 = true := force (fun z => s35190 h t22 x0 z t10)
  have t26 : v a528 = false := force (fun z => s18917 h z t23 t25)
  have t27 : v a600 = true := force (fun z => s31716 h t24 z)
  have t28 : v a960 = true := force (fun z => s31870 h t11 t14 t26 z)
  exact s31711 h t27 t28
theorem p141 (h : Rules v units) : v a658 = false → False := by
  intro x0
  have t0 : v a523 = true := force (fun z => p140 h z)
  exact s35488 h t0 x0
theorem p142 (h : Rules v units) : v a560 = true → False := by
  intro x0
  have t0 : v a523 = true := force (fun z => p140 h z)
  have t1 : v a899 = false := force (fun z => p69 h z)
  exact s35555 h t0 x0 t1
theorem p143 (h : Rules v units) : v a453 = true → False := by
  intro x0
  have t0 : v a523 = true := force (fun z => p140 h z)
  have t1 : v a352 = true := force (fun z => s35751 h z)
  exact s18303 h t1 x0 t0
theorem p144 (h : Rules v units) : v a481 = true → False := by
  intro x0
  have t0 : v a523 = true := force (fun z => p140 h z)
  have t1 : v a360 = true := force (fun z => p8 h z)
  exact s18359 h t1 x0 t0
theorem p145 (h : Rules v units) : v a1018 = true → False := by
  intro x0
  have t0 : v a658 = true := force (fun z => p141 h z)
  exact s35483 h t0 x0
theorem p146 (h : Rules v units) : v a464 = true → False := by
  intro x0
  have t0 : v a453 = false := force (fun z => p143 h z)
  have t1 : v a513 = false := force (fun z => p70 h z)
  exact s13175 h t0 x0 t1
theorem p147 (h : Rules v units) : v a492 = true → False := by
  intro x0
  have t0 : v a481 = false := force (fun z => p144 h z)
  have t1 : v a513 = false := force (fun z => p70 h z)
  exact s13623 h t0 x0 t1
theorem p148 (h : Rules v units) : v a552 = false → False := by
  intro x0
  have t0 : v a1018 = false := force (fun z => p145 h z)
  have t1 : v a506 = false := force (fun z => p1 h z)
  have t2 : v a531 = false := force (fun z => p42 h z)
  exact s35512 h t1 t2 x0 t0
theorem p149 (h : Rules v units) : v a354 = false → False := by
  intro x0
  have t0 : v a464 = false := force (fun z => p146 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  have t2 : v a276 = false := force (fun z => p14 h z)
  exact s24002 h t1 t2 x0 t0
theorem p150 (h : Rules v units) : v a241 = false → False := by
  intro x0
  have t0 : v a492 = false := force (fun z => p147 h z)
  have t1 : v a1 = false := force (fun z => p95 h z)
  have t2 : v a110 = false := force (fun z => p117 h z)
  exact s19146 h t1 t2 x0 t0
theorem p151 (h : Rules v units) : v a541 = true → False := by
  intro x0
  have t0 : v a552 = true := force (fun z => p148 h z)
  have t1 : v a426 = true := force (fun z => p137 h z)
  exact s18663 h t1 x0 t0
theorem p152 (h : Rules v units) : v a545 = true → False := by
  intro x0
  have t0 : v a541 = false := force (fun z => p151 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s14445 h t0 x0 t1
theorem p153 (h : Rules v units) : v a526 = false → False := by
  intro x0
  have t0 : v a541 = false := force (fun z => p151 h z)
  have t1 : v a505 = false := force (fun z => p0 h z)
  have t2 : v a551 = false := force (fun z => s35750 h z)
  exact s26909 h t1 x0 t0 t2
theorem p154 (h : Rules v units) : v a375 = true → False := by
  intro x0
  have t0 : v a526 = true := force (fun z => p153 h z)
  have t1 : v a279 = true := force (fun z => p125 h z)
  exact s17772 h t1 x0 t0
theorem p155 (h : Rules v units) : v a717 = false → False := by
  intro x0
  have t0 : v a375 = false := force (fun z => p154 h z)
  have t1 : v a213 = false := force (fun z => p97 h z)
  exact s31365 h t1 t0 x0
theorem p156 (h : Rules v units) : v a837 = true → False := by
  intro x0
  have t0 : v a717 = true := force (fun z => p155 h z)
  exact s31335 h x0 t0
theorem p157 (h : Rules v units) : v a478 = true → False := by
  intro x0
  have t0 : v a837 = false := force (fun z => p156 h z)
  have t1 : v a239 = true := force (fun z => p115 h z)
  exact s31380 h t1 x0 t0
theorem p158 (h : Rules v units) : v a511 = false → False := by
  intro x0
  have t0 : v a478 = false := force (fun z => p157 h z)
  have t1 : v a479 = true := force (fun z => p41 h z)
  exact s13603 h t0 t1 x0
theorem p159 (h : Rules v units) : v a450 = true → False := by
  intro x0
  have t0 : v a511 = true := force (fun z => p158 h z)
  have t1 : v a352 = true := force (fun z => s35751 h z)
  exact s18291 h t1 x0 t0
theorem p160 (h : Rules v units) : v a512 = false → False := by
  intro x0
  have t0 : v a450 = false := force (fun z => p159 h z)
  have t1 : v a545 = false := force (fun z => p152 h z)
  have t2 : v a1002 = false := force (fun z => p37 h z)
  exact s34997 h t0 x0 t1 t2
theorem p161 (h : Rules v units) : v a549 = false → False := by
  intro x0
  have t0 : v a450 = false := force (fun z => p159 h z)
  have t1 : v a513 = false := force (fun z => p70 h z)
  have t2 : v a1004 = false := force (fun z => p39 h z)
  exact s35183 h t0 t1 x0 t2
theorem p162 (h : Rules v units) : v a546 = true → False := by
  intro x0
  have t0 : v a512 = true := force (fun z => p160 h z)
  have t1 : v a898 = false := force (fun z => p68 h z)
  exact s35499 h t0 x0 t1
theorem p163 (h : Rules v units) : v a431 = false → False := by
  intro x0
  have t0 : v a551 = false := force (fun z => s35750 h z)
  have t1 : v a346 = false := force (fun z => p134 h z)
  have t2 : v a354 = true := force (fun z => p149 h z)
  have t3 : v a560 = false := force (fun z => p142 h z)
  have t4 : v a42 = false := force (fun z => p16 h z)
  have t5 : v a546 = false := force (fun z => p162 h z)
  have t6 : v a446 = true := force (fun z => p22 h z)
  have t7 : v a983 = true := force (fun z => s33923 h t1 x0 t0 z)
  have t8 : v a742 = true := force (fun z => s33771 h t1 x0 z)
  have t9 : v a623 = false := force (fun z => s33838 h z t7)
  have t10 : v a862 = false := force (fun z => s33751 h z t8)
  have t11 : v a365 = false := force (fun z => s33841 h z t9)
  have t12 : v a463 = false := force (fun z => s33778 h t2 z t10)
  have t13 : v a502 = true := force (fun z => s21399 h t4 t11 z t3)
  have t14 : v a763 = true := force (fun z => s35045 h t12 t5 z)
  have t15 : v a883 = true := force (fun z => s35022 h t6 t13 z)
  exact s35003 h t15 t14
theorem p164 (h : Rules v units) : v a559 = true → False := by
  intro x0
  have t0 : v a431 = true := force (fun z => p163 h z)
  have t1 : v a552 = true := force (fun z => p148 h z)
  exact s18674 h t0 t1 x0
theorem p165 (h : Rules v units) : v a960 = false → False := by
  intro x0
  have t0 : v a535 = false := force (fun z => p50 h z)
  have t1 : v a375 = false := force (fun z => p154 h z)
  have t2 : v a213 = false := force (fun z => p97 h z)
  have t3 : v a279 = true := force (fun z => p125 h z)
  have t4 : v a549 = true := force (fun z => p161 h z)
  have t5 : v a559 = false := force (fun z => p164 h z)
  have t6 : v a377 = true := force (fun z => s31872 h t2 z t0 x0)
  have t7 : v a528 = true := force (fun z => s31870 h t2 t1 z x0)
  have t8 : v a536 = false := force (fun z => s17782 h t3 t6 z)
  have t9 : v a905 = true := force (fun z => s35633 h t7 t4 z)
  have t10 : v a785 = true := force (fun z => s35646 h t8 t5 z)
  exact s35622 h t9 t10
theorem p166 (h : Rules v units) : v a600 = true → False := by
  intro x0
  have t0 : v a960 = true := force (fun z => p165 h z)
  exact s31711 h x0 t0
theorem p167 (h : Rules v units) : v a244 = true → False := by
  intro x0
  have t0 : v a600 = false := force (fun z => p166 h z)
  exact s31716 h x0 t0
theorem p168 (h : Rules v units) : v a503 = false → False := by
  intro x0
  have t0 : v a244 = false := force (fun z => p167 h z)
  have t1 : v a1 = false := force (fun z => p95 h z)
  have t2 : v a110 = false := force (fun z => p117 h z)
  exact s19157 h t1 t2 t0 x0
theorem p169 (h : Rules v units) : v a524 = false → False := by
  intro x0
  have t0 : v a503 = true := force (fun z => p168 h z)
  have t1 : v a481 = false := force (fun z => p144 h z)
  exact s13709 h t1 t0 x0
theorem p170 (h : Rules v units) : v a652 = false → False := by
  intro x0
  have t0 : v a503 = true := force (fun z => p168 h z)
  exact s35358 h t0 x0
theorem p171 (h : Rules v units) : v a659 = false → False := by
  intro x0
  have t0 : v a524 = true := force (fun z => p169 h z)
  exact s35525 h t0 x0
theorem p172 (h : Rules v units) : v a1012 = true → False := by
  intro x0
  have t0 : v a652 = true := force (fun z => p170 h z)
  exact s35352 h t0 x0
theorem p173 (h : Rules v units) : v a1019 = true → False := by
  intro x0
  have t0 : v a659 = true := force (fun z => p171 h z)
  exact s35520 h t0 x0
theorem p174 (h : Rules v units) : v a491 = false → False := by
  intro x0
  have t0 : v a1012 = false := force (fun z => p172 h z)
  have t1 : v a546 = false := force (fun z => p162 h z)
  have t2 : v a559 = false := force (fun z => p164 h z)
  exact s35431 h x0 t1 t2 t0
theorem p175 (h : Rules v units) : v a536 = false → False := by
  intro x0
  have t0 : v a1019 = false := force (fun z => p173 h z)
  have t1 : v a507 = false := force (fun z => p2 h z)
  have t2 : v a559 = false := force (fun z => p164 h z)
  exact s35565 h t1 x0 t2 t0
theorem p176 (h : Rules v units) : v a839 = false → False := by
  intro x0
  have t0 : v a491 = true := force (fun z => p174 h z)
  have t1 : v a241 = true := force (fun z => p150 h z)
  exact s31610 h t1 t0 x0
theorem p177 (h : Rules v units) : v a377 = true → False := by
  intro x0
  have t0 : v a536 = true := force (fun z => p175 h z)
  have t1 : v a279 = true := force (fun z => p125 h z)
  exact s17782 h t1 x0 t0
theorem p178 (h : Rules v units) : v a719 = true → False := by
  intro x0
  have t0 : v a839 = true := force (fun z => p176 h z)
  exact s31543 h t0 x0
theorem p179 (h : Rules v units) : False := by
  have t0 : v a377 = false := force (fun z => p177 h z)
  have t1 : v a719 = false := force (fun z => p178 h z)
  have t2 : v a213 = false := force (fun z => p97 h z)
  exact s31579 h t2 t0 t1
theorem endpoint (g : Coloring) (hp : Packet g)
    (h0 : g 6 7 8 = true)
    (h1 : g 7 8 9 = true)
    (h2 : g 2 3 4 = false)
    (h3 : g 11 12 13 = false)
    (h4 : g 4 6 8 = true)
    (h5 : g 7 9 11 = true)
    : Outcome g := by
  apply Classical.byContradiction;intro hn
  apply p179 (v:=atomValue g)
  apply rules hp hn
  intro u hu
  simp only [units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
#print axioms endpoint
end W386H1TT
