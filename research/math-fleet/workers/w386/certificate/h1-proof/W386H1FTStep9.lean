import W386H1FTStep8
namespace W386H1FT
open W386Endpoint W40Rules W40Coloring W40Atoms
variable {v : Atom → Bool}
theorem p492 (h : Rules v units) : v a482 = false → v a360 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s24020 h t0 x2 x1 x0
theorem p493 (h : Rules v units) : v a365 = false → v a502 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s24040 h t0 x2 x0 x1
theorem p494 (h : Rules v units) : v a366 = false → v a504 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s24042 h t0 x2 x0 x1
theorem p495 (h : Rules v units) : v a278 = false → v a369 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a513 = false := force (fun z => p39 h z)
  exact s24051 h t0 x0 x1 t1
theorem p496 (h : Rules v units) : v a278 = false → v a370 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a516 = false := force (fun z => p16 h z)
  exact s24054 h t0 x0 x1 t1
theorem p497 (h : Rules v units) : v a278 = false → v a371 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a520 = false := force (fun z => p31 h z)
  exact s24058 h t0 x0 x1 t1
theorem p498 (h : Rules v units) : v a372 = false → v a278 = false → v a523 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s24061 h t0 x1 x0 x2
theorem p499 (h : Rules v units) : v a372 = false → v a278 = false → v a524 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s24062 h t0 x1 x0 x2
theorem p500 (h : Rules v units) : v a373 = false → v a278 = false → v a525 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s24063 h t0 x1 x0 x2
theorem p501 (h : Rules v units) : v a281 = false → v a386 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s24089 h t0 x0 x1 t1
theorem p502 (h : Rules v units) : v a283 = false → v a393 = false → v a560 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s24098 h t0 x0 x1 x2
theorem p503 (h : Rules v units) : v a414 = false → v a288 = false → v a198 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s24171 h x2 x1 x0 t0
theorem p504 (h : Rules v units) : v a416 = false → v a288 = false → v a198 = false → False := by
  intro x0 x1 x2
  have t0 : v a520 = false := force (fun z => p31 h z)
  exact s24178 h x2 x1 x0 t0
theorem p505 (h : Rules v units) : v a422 = false → v a289 = false → v a198 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s24193 h x2 x1 x0 t0
theorem p506 (h : Rules v units) : v a305 = false → v a478 = false → v a200 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s24311 h x2 x0 x1 t0
theorem p507 (h : Rules v units) : v a306 = false → v a486 = false → v a200 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s24333 h x2 x0 x1 t0
theorem p508 (h : Rules v units) : v a414 = false → v a209 = false → v a343 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s24501 h x1 x2 x0 t0
theorem p509 (h : Rules v units) : v a416 = false → v a209 = false → v a343 = false → False := by
  intro x0 x1 x2
  have t0 : v a520 = false := force (fun z => p31 h z)
  exact s24508 h x1 x2 x0 t0
theorem p510 (h : Rules v units) : v a422 = false → v a209 = false → v a344 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s24523 h x1 x2 x0 t0
theorem p511 (h : Rules v units) : v a346 = false → v a431 = false → v a209 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s24539 h x2 x0 x1 t0
theorem p512 (h : Rules v units) : v a458 = false → v a210 = false → v a353 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s24607 h x1 x2 x0 t0
theorem p513 (h : Rules v units) : v a478 = false → v a360 = false → v a211 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s24641 h x2 x1 x0 t0
theorem p514 (h : Rules v units) : v a486 = false → v a211 = false → v a361 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s24663 h x1 x2 x0 t0
theorem p515 (h : Rules v units) : v a212 = false → v a370 = false → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s24714 h x0 x1 t0 t1
theorem p516 (h : Rules v units) : v a213 = false → v a376 = false → False := by
  intro x0 x1
  have t0 : v a531 = false := force (fun z => p9 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s24734 h x0 x1 t0 t1
theorem p517 (h : Rules v units) : v a459 = false → v a220 = false → v a538 = false → False := by
  intro x0 x1 x2
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s24820 h x1 t0 x0 x2
theorem p518 (h : Rules v units) : v a220 = false → v a400 = false → v a467 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s24833 h x0 x1 x2 t0
theorem p519 (h : Rules v units) : v a405 = false → v a478 = false → v a221 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s24851 h x2 x0 x1 t0
theorem p520 (h : Rules v units) : v a486 = false → v a406 = false → v a221 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s24873 h x2 x1 x0 t0
theorem p521 (h : Rules v units) : v a222 = false → v a415 = false → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s24924 h x0 x1 t0 t1
theorem p522 (h : Rules v units) : v a223 = false → v a421 = false → False := by
  intro x0 x1
  have t0 : v a531 = false := force (fun z => p9 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s24944 h x0 x1 t0 t1
theorem p523 (h : Rules v units) : v a548 = false → v a478 = false → v a239 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s25117 h x2 x1 t0 x0
theorem p524 (h : Rules v units) : v a549 = false → v a478 = false → v a239 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s25118 h x2 x1 t0 x0
theorem p525 (h : Rules v units) : v a248 = false → v a541 = false → v a511 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s25185 h x0 x2 x1 t0
theorem p526 (h : Rules v units) : v a314 = false → v a541 = false → v a511 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s25977 h x0 x2 x1 t0
theorem p527 (h : Rules v units) : v a458 = false → v a341 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  have t1 : v a535 = false := force (fun z => p18 h z)
  exact s26071 h x1 t0 x0 t1
theorem p528 (h : Rules v units) : v a400 = false → v a467 = false → v a341 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s26087 h x2 x0 x1 t0
theorem p529 (h : Rules v units) : v a405 = false → v a478 = false → v a342 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s26105 h x2 x0 x1 t0
theorem p530 (h : Rules v units) : v a486 = false → v a406 = false → v a342 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s26127 h x2 x1 x0 t0
theorem p531 (h : Rules v units) : v a343 = false → v a415 = false → False := by
  intro x0 x1
  have t0 : v a516 = false := force (fun z => p16 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s26178 h x0 x1 t0 t1
theorem p532 (h : Rules v units) : v a344 = false → v a421 = false → False := by
  intro x0 x1
  have t0 : v a531 = false := force (fun z => p9 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s26198 h x0 x1 t0 t1
theorem p533 (h : Rules v units) : v a478 = false → v a548 = false → v a360 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s26371 h x2 x0 t0 x1
theorem p534 (h : Rules v units) : v a478 = false → v a549 = false → v a360 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s26372 h x2 x0 t0 x1
theorem p535 (h : Rules v units) : v a369 = false → v a541 = false → v a511 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s26439 h x0 x2 x1 t0
theorem p536 (h : Rules v units) : v a405 = false → v a478 = false → v a548 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s26623 h x0 x1 t0 x2
theorem p537 (h : Rules v units) : v a405 = false → v a478 = false → v a549 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s26624 h x0 x1 t0 x2
theorem p538 (h : Rules v units) : v a414 = false → v a541 = false → v a511 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s26691 h x0 x2 x1 t0
theorem p539 (h : Rules v units) : v a548 = false → v a478 = false → v a560 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s26882 h x1 t0 x0 x2
theorem p540 (h : Rules v units) : v a526 = false → v a541 = false → False := by
  intro x0 x1
  have t0 : v a505 = false := force (fun z => p0 h z)
  have t1 : v a551 = false := force (fun z => s35750 h z)
  exact s26909 h t0 x0 x1 t1
theorem p541 (h : Rules v units) : v a552 = false → v a559 = false → False := by
  intro x0 x1
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a531 = false := force (fun z => p9 h z)
  exact s26921 h t0 t1 x0 x1
theorem p542 (h : Rules v units) : v a554 = false → v a560 = false → False := by
  intro x0 x1
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a532 = false := force (fun z => p10 h z)
  exact s26922 h t0 t1 x0 x1
theorem p543 (h : Rules v units) : v a925 = false → v a15 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s26981 h x1 t0 x2 x0
theorem p544 (h : Rules v units) : v a30 = false → v a687 = false → False := by
  intro x0 x1
  have t0 : v a296 = false := force (fun z => p5 h z)
  exact s27050 h x0 t0 x1
theorem p545 (h : Rules v units) : v a41 = false → v a687 = false → False := by
  intro x0 x1
  have t0 : v a351 = false := force (fun z => p6 h z)
  exact s27054 h x0 t0 x1
theorem p546 (h : Rules v units) : v a51 = false → v a687 = false → False := by
  intro x0 x1
  have t0 : v a396 = false := force (fun z => p7 h z)
  exact s27056 h x0 t0 x1
theorem p547 (h : Rules v units) : v a109 = false → v a927 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a230 = false := force (fun z => p4 h z)
  exact s27060 h x2 x0 t0 x1
theorem p548 (h : Rules v units) : v a927 = false → v a15 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s27067 h x1 t0 x2 x0
theorem p549 (h : Rules v units) : v a15 = false → v a927 = false → v a199 = false → False := by
  intro x0 x1 x2
  have t0 : v a296 = false := force (fun z => p5 h z)
  exact s27069 h x0 x2 t0 x1
theorem p550 (h : Rules v units) : v a928 = false → v a278 = false → v a15 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s27143 h x2 t0 x1 x0
theorem p551 (h : Rules v units) : v a7 = true → v a809 = false → False := by
  intro x0 x1
  have t0 : v a169 = true := force (fun z => p23 h z)
  exact s27185 h x0 t0 x1
theorem p552 (h : Rules v units) : v a20 = true → v a809 = false → False := by
  intro x0 x1
  have t0 : v a247 = true := force (fun z => p24 h z)
  exact s27197 h x0 t0 x1
theorem p553 (h : Rules v units) : v a43 = true → v a809 = false → False := by
  intro x0 x1
  have t0 : v a368 = true := force (fun z => p26 h z)
  exact s27215 h x0 t0 x1
theorem p554 (h : Rules v units) : v a53 = true → v a809 = false → False := by
  intro x0 x1
  have t0 : v a413 = true := force (fun z => p27 h z)
  exact s27221 h x0 t0 x1
theorem p555 (h : Rules v units) : v a202 = false → v a106 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27229 h x2 x1 x0 t0
theorem p556 (h : Rules v units) : v a213 = false → v a107 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27230 h x2 x1 x0 t0
theorem p557 (h : Rules v units) : v a108 = false → v a223 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27231 h x2 x0 x1 t0
theorem p558 (h : Rules v units) : v a240 = false → v a110 = false → v a1 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27233 h x2 x1 x0 t0
theorem p559 (h : Rules v units) : v a2 = false → v a279 = false → v a119 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27235 h x0 x2 x1 t0
theorem p560 (h : Rules v units) : v a2 = false → v a120 = false → v a289 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27236 h x0 x1 x2 t0
theorem p561 (h : Rules v units) : v a121 = false → v a2 = false → v a298 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27237 h x1 x0 x2 t0
theorem p562 (h : Rules v units) : v a122 = false → v a2 = false → v a306 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27238 h x1 x0 x2 t0
theorem p563 (h : Rules v units) : v a131 = false → v a3 = false → v a344 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27240 h x1 x0 x2 t0
theorem p564 (h : Rules v units) : v a133 = false → v a3 = false → v a361 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27242 h x1 x0 x2 t0
theorem p565 (h : Rules v units) : v a143 = false → v a4 = false → v a406 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27245 h x1 x0 x2 t0
theorem p566 (h : Rules v units) : v a15 = false → v a279 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a929 = false := force (fun z => p40 h z)
  exact s27250 h x0 t0 x1 t1
theorem p567 (h : Rules v units) : v a16 = false → v a209 = false → v a344 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27255 h x0 x1 x2 t0
theorem p568 (h : Rules v units) : v a211 = false → v a16 = false → v a361 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27257 h x1 x0 x2 t0
theorem p569 (h : Rules v units) : v a17 = false → v a221 = false → v a406 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27260 h x0 x1 x2 t0
theorem p570 (h : Rules v units) : v a342 = false → v a406 = false → v a40 = false → False := by
  intro x0 x1 x2
  have t0 : v a929 = false := force (fun z => p40 h z)
  exact s27276 h x2 x0 x1 t0
theorem p571 (h : Rules v units) : v a109 = false → v a701 = false → False := by
  intro x0 x1
  have t0 : v a230 = false := force (fun z => p4 h z)
  exact s29406 h x0 t0 x1
theorem p572 (h : Rules v units) : v a121 = false → v a701 = false → False := by
  intro x0 x1
  have t0 : v a296 = false := force (fun z => p5 h z)
  exact s29412 h x0 t0 x1
theorem p573 (h : Rules v units) : v a132 = false → v a701 = false → False := by
  intro x0 x1
  have t0 : v a351 = false := force (fun z => p6 h z)
  exact s29416 h x0 t0 x1
theorem p574 (h : Rules v units) : v a142 = false → v a701 = false → False := by
  intro x0 x1
  have t0 : v a396 = false := force (fun z => p7 h z)
  exact s29418 h x0 t0 x1
theorem p575 (h : Rules v units) : v a941 = false → v a106 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s29419 h x1 t0 x2 x0
theorem p576 (h : Rules v units) : v a199 = false → v a106 = false → v a941 = false → False := by
  intro x0 x1 x2
  have t0 : v a296 = false := force (fun z => p5 h z)
  exact s29421 h x1 x0 t0 x2
theorem p577 (h : Rules v units) : v a941 = false → v a119 = false → v a276 = false → False := by
  intro x0 x1 x2
  have t0 : v a351 = false := force (fun z => p6 h z)
  exact s29426 h x1 x2 t0 x0
theorem p578 (h : Rules v units) : v a942 = false → v a278 = false → v a106 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s29467 h x2 t0 x1 x0
theorem p579 (h : Rules v units) : v a111 = true → v a823 = false → False := by
  intro x0 x1
  have t0 : v a247 = true := force (fun z => p24 h z)
  exact s29506 h x0 t0 x1
theorem p580 (h : Rules v units) : v a134 = true → v a823 = false → False := by
  intro x0 x1
  have t0 : v a368 = true := force (fun z => p26 h z)
  exact s29524 h x0 t0 x1
theorem p581 (h : Rules v units) : v a142 = false → v a703 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s29527 h x0 t0 x1
theorem p582 (h : Rules v units) : v a144 = true → v a823 = false → False := by
  intro x0 x1
  have t0 : v a413 = true := force (fun z => p27 h z)
  exact s29530 h x0 t0 x1
theorem p583 (h : Rules v units) : v a161 = true → v a823 = false → False := by
  intro x0 x1
  have t0 : v a477 = true := force (fun z => s35746 h z)
  exact s29536 h x0 t0 x1
theorem p584 (h : Rules v units) : v a106 = false → v a279 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a943 = false := force (fun z => p41 h z)
  exact s29538 h x0 t0 x1 t1
theorem p585 (h : Rules v units) : v a289 = false → v a198 = false → v a106 = false → False := by
  intro x0 x1 x2
  have t0 : v a943 = false := force (fun z => p41 h z)
  exact s29539 h x2 x1 x0 t0
theorem p586 (h : Rules v units) : v a199 = false → v a298 = false → v a106 = false → False := by
  intro x0 x1 x2
  have t0 : v a943 = false := force (fun z => p41 h z)
  exact s29540 h x2 x0 x1 t0
theorem p587 (h : Rules v units) : v a306 = false → v a106 = false → v a200 = false → False := by
  intro x0 x1 x2
  have t0 : v a943 = false := force (fun z => p41 h z)
  exact s29541 h x1 x2 x0 t0
theorem p588 (h : Rules v units) : v a209 = false → v a107 = false → v a344 = false → False := by
  intro x0 x1 x2
  have t0 : v a943 = false := force (fun z => p41 h z)
  exact s29543 h x1 x0 x2 t0
theorem p589 (h : Rules v units) : v a210 = false → v a107 = false → v a353 = false → False := by
  intro x0 x1 x2
  have t0 : v a943 = false := force (fun z => p41 h z)
  exact s29544 h x1 x0 x2 t0
theorem p590 (h : Rules v units) : v a211 = false → v a107 = false → v a361 = false → False := by
  intro x0 x1 x2
  have t0 : v a943 = false := force (fun z => p41 h z)
  exact s29545 h x1 x0 x2 t0
theorem p591 (h : Rules v units) : v a220 = false → v a108 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  have t1 : v a943 = false := force (fun z => p41 h z)
  exact s29547 h x1 x0 t0 t1
theorem p592 (h : Rules v units) : v a108 = false → v a221 = false → v a406 = false → False := by
  intro x0 x1 x2
  have t0 : v a943 = false := force (fun z => p41 h z)
  exact s29548 h x0 x1 x2 t0
theorem p593 (h : Rules v units) : v a120 = false → v a286 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  have t1 : v a943 = false := force (fun z => p41 h z)
  exact s29557 h x0 x1 t0 t1
theorem p594 (h : Rules v units) : v a287 = false → v a406 = false → v a120 = false → False := by
  intro x0 x1 x2
  have t0 : v a943 = false := force (fun z => p41 h z)
  exact s29558 h x2 x0 x1 t0
theorem p595 (h : Rules v units) : v a131 = false → v a341 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  have t1 : v a943 = false := force (fun z => p41 h z)
  exact s29563 h x0 x1 t0 t1
theorem p596 (h : Rules v units) : v a342 = false → v a406 = false → v a131 = false → False := by
  intro x0 x1 x2
  have t0 : v a943 = false := force (fun z => p41 h z)
  exact s29564 h x2 x0 x1 t0
theorem p597 (h : Rules v units) : v a199 = false → v a714 = false → False := by
  intro x0 x1
  have t0 : v a296 = false := force (fun z => p5 h z)
  exact s31229 h x0 t0 x1
theorem p598 (h : Rules v units) : v a276 = false → v a954 = false → False := by
  intro x0 x1
  have t0 : v a351 = false := force (fun z => p6 h z)
  have t1 : v a197 = false := force (fun z => s35749 h z)
  exact s31237 h t1 x0 t0 x1
theorem p599 (h : Rules v units) : v a955 = false → v a343 = false → v a275 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31267 h t0 x2 x1 x0
theorem p600 (h : Rules v units) : v a276 = false → v a955 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a352 = false := force (fun z => s35751 h z)
  exact s31268 h t0 x0 t1 x1
theorem p601 (h : Rules v units) : v a955 = false → v a360 = false → v a277 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31269 h t0 x2 x1 x0
theorem p602 (h : Rules v units) : v a279 = false → v a716 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31286 h t0 x0 x1
theorem p603 (h : Rules v units) : v a212 = true → v a836 = false → False := by
  intro x0 x1
  have t0 : v a368 = true := force (fun z => p26 h z)
  exact s31301 h x0 t0 x1
theorem p604 (h : Rules v units) : v a220 = false → v a716 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s31304 h x0 t0 x1
theorem p605 (h : Rules v units) : v a222 = true → v a836 = false → False := by
  intro x0 x1
  have t0 : v a413 = true := force (fun z => p27 h z)
  exact s31307 h x0 t0 x1
theorem p606 (h : Rules v units) : v a239 = true → v a836 = false → False := by
  intro x0 x1
  have t0 : v a477 = true := force (fun z => s35746 h z)
  exact s31313 h x0 t0 x1
theorem p607 (h : Rules v units) : v a275 = false → v a344 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a956 = false := force (fun z => p42 h z)
  exact s31315 h t0 x0 x1 t1
theorem p608 (h : Rules v units) : v a276 = false → v a353 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a956 = false := force (fun z => p42 h z)
  exact s31316 h t0 x0 x1 t1
theorem p609 (h : Rules v units) : v a277 = false → v a361 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  have t1 : v a956 = false := force (fun z => p42 h z)
  exact s31317 h t0 x0 x1 t1
theorem p610 (h : Rules v units) : v a198 = false → v a286 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  have t1 : v a956 = false := force (fun z => p42 h z)
  exact s31319 h x0 x1 t0 t1
theorem p611 (h : Rules v units) : v a287 = false → v a406 = false → v a198 = false → False := by
  intro x0 x1 x2
  have t0 : v a956 = false := force (fun z => p42 h z)
  exact s31320 h x2 x0 x1 t0
theorem p612 (h : Rules v units) : v a209 = false → v a341 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  have t1 : v a956 = false := force (fun z => p42 h z)
  exact s31325 h x0 x1 t0 t1
theorem p613 (h : Rules v units) : v a342 = false → v a406 = false → v a209 = false → False := by
  intro x0 x1 x2
  have t0 : v a956 = false := force (fun z => p42 h z)
  exact s31326 h x2 x0 x1 t0
theorem p614 (h : Rules v units) : v a280 = false → v a717 = false → False := by
  intro x0 x1
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31345 h t0 x0 x1
theorem p615 (h : Rules v units) : v a345 = false → v a275 = false → v a957 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31386 h t0 x1 x0 x2
theorem p616 (h : Rules v units) : v a354 = false → v a276 = false → v a957 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31387 h t0 x1 x0 x2
theorem p617 (h : Rules v units) : v a362 = false → v a277 = false → v a957 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31388 h t0 x1 x0 x2
theorem p618 (h : Rules v units) : v a375 = false → v a279 = false → v a957 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31390 h t0 x1 x0 x2
theorem p619 (h : Rules v units) : v a220 = false → v a456 = false → v a957 = false → False := by
  intro x0 x1 x2
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s31413 h x0 t0 x1 x2
theorem p620 (h : Rules v units) : v a239 = true → v a838 = false → False := by
  intro x0 x1
  have t0 : v a479 = true := force (fun z => p8 h z)
  exact s31475 h x0 t0 x1
theorem p621 (h : Rules v units) : v a240 = true → v a838 = false → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s31477 h x0 t0 x1
theorem p622 (h : Rules v units) : v a346 = false → v a275 = false → v a958 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31487 h t0 x1 x0 x2
theorem p623 (h : Rules v units) : v a355 = false → v a276 = false → v a958 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31488 h t0 x1 x0 x2
theorem p624 (h : Rules v units) : v a282 = false → v a390 = false → v a960 = false → False := by
  intro x0 x1 x2
  have t0 : v a197 = false := force (fun z => s35749 h z)
  exact s31819 h t0 x0 x1 x2
theorem p625 (h : Rules v units) : v a331 = false → v a204 = false → v a960 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s31847 h x1 x0 t0 x2
theorem p626 (h : Rules v units) : v a377 = false → v a213 = false → v a960 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s31872 h x1 x0 t0 x2
theorem p627 (h : Rules v units) : v a422 = false → v a223 = false → v a960 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s31893 h x1 x0 t0 x2
theorem p628 (h : Rules v units) : v a960 = false → v a478 = false → v a239 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s31913 h x2 x1 t0 x0
theorem p629 (h : Rules v units) : v a255 = false → v a960 = false → False := by
  intro x0 x1
  have t0 : v a551 = false := force (fun z => s35750 h z)
  have t1 : v a531 = false := force (fun z => p9 h z)
  exact s31930 h x0 t1 t0 x1
theorem p630 (h : Rules v units) : v a278 = true → v a848 = false → False := by
  intro x0 x1
  have t0 : v a368 = true := force (fun z => p26 h z)
  exact s32644 h x0 t0 x1
theorem p631 (h : Rules v units) : v a728 = false → v a286 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s32647 h x1 t0 x0
theorem p632 (h : Rules v units) : v a305 = true → v a848 = false → False := by
  intro x0 x1
  have t0 : v a477 = true := force (fun z => s35746 h z)
  exact s32656 h x0 t0 x1
theorem p633 (h : Rules v units) : v a456 = false → v a286 = false → v a969 = false → False := by
  intro x0 x1 x2
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s32718 h x1 t0 x0 x2
theorem p634 (h : Rules v units) : v a305 = true → v a850 = false → False := by
  intro x0 x1
  have t0 : v a479 = true := force (fun z => p8 h z)
  exact s32765 h x0 t0 x1
theorem p635 (h : Rules v units) : v a414 = false → v a288 = false → v a972 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s33057 h x1 x0 t0 x2
theorem p636 (h : Rules v units) : v a972 = false → v a300 = false → v a467 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s33080 h x1 x2 t0 x0
theorem p637 (h : Rules v units) : v a972 = false → v a305 = false → v a478 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s33082 h x1 x2 t0 x0
theorem p638 (h : Rules v units) : v a306 = false → v a486 = false → v a972 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s33087 h x0 x1 t0 x2
theorem p639 (h : Rules v units) : v a321 = false → v a972 = false → False := by
  intro x0 x1
  have t0 : v a551 = false := force (fun z => s35750 h z)
  have t1 : v a531 = false := force (fun z => p9 h z)
  exact s33099 h x0 t1 t0 x1
theorem p640 (h : Rules v units) : v a739 = false → v a341 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s33641 h x1 t0 x0
theorem p641 (h : Rules v units) : v a360 = true → v a859 = false → False := by
  intro x0 x1
  have t0 : v a477 = true := force (fun z => s35746 h z)
  exact s33650 h x0 t0 x1
theorem p642 (h : Rules v units) : v a456 = false → v a341 = false → v a980 = false → False := by
  intro x0 x1 x2
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s33685 h x1 t0 x0 x2
theorem p643 (h : Rules v units) : v a361 = true → v a861 = false → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s33721 h x0 t0 x1
theorem p644 (h : Rules v units) : v a414 = false → v a983 = false → v a343 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s33915 h x2 x0 t0 x1
theorem p645 (h : Rules v units) : v a422 = false → v a983 = false → v a344 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s33920 h x2 x0 t0 x1
theorem p646 (h : Rules v units) : v a458 = false → v a983 = false → v a353 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s33935 h x2 x0 t0 x1
theorem p647 (h : Rules v units) : v a355 = false → v a983 = false → v a467 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s33938 h x0 x2 t0 x1
theorem p648 (h : Rules v units) : v a478 = false → v a983 = false → v a360 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s33940 h x2 x0 t0 x1
theorem p649 (h : Rules v units) : v a486 = false → v a983 = false → v a361 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s33945 h x2 x0 t0 x1
theorem p650 (h : Rules v units) : v a495 = false → v a363 = false → v a983 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s33948 h x1 x0 t0 x2
theorem p651 (h : Rules v units) : v a376 = false → v a983 = false → False := by
  intro x0 x1
  have t0 : v a551 = false := force (fun z => s35750 h z)
  have t1 : v a531 = false := force (fun z => p9 h z)
  exact s33957 h x0 t1 t0 x1
theorem p652 (h : Rules v units) : v a369 = false → v a548 = false → v a984 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s34112 h x0 t0 x1 x2
theorem p653 (h : Rules v units) : v a549 = false → v a369 = false → v a985 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s34320 h x1 t0 x0 x2
theorem p654 (h : Rules v units) : v a456 = false → v a750 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s34382 h t0 x0 x1
theorem p655 (h : Rules v units) : v a406 = true → v a871 = false → False := by
  intro x0 x1
  have t0 : v a485 = true := force (fun z => s35752 h z)
  exact s34410 h x0 t0 x1
theorem p656 (h : Rules v units) : v a458 = false → v a752 = false → False := by
  intro x0 x1
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s34443 h t0 x0 x1
theorem p657 (h : Rules v units) : v a431 = false → v a753 = false → False := by
  intro x0 x1
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s34538 h x0 t0 x1
theorem p658 (h : Rules v units) : v a528 = false → v a456 = false → v a993 = false → False := by
  intro x0 x1 x2
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s34548 h t0 x1 x0 x2
theorem p659 (h : Rules v units) : v a458 = false → v a993 = false → False := by
  intro x0 x1
  have t0 : v a535 = false := force (fun z => p18 h z)
  have t1 : v a398 = false := force (fun z => p190 h z)
  exact s34550 h t1 x0 t0 x1
theorem p660 (h : Rules v units) : v a400 = false → v a467 = false → v a993 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s34553 h x0 x1 t0 x2
theorem p661 (h : Rules v units) : v a486 = false → v a406 = false → v a993 = false → False := by
  intro x0 x1 x2
  have t0 : v a535 = false := force (fun z => p18 h z)
  exact s34560 h x1 x0 t0 x2
theorem p662 (h : Rules v units) : v a408 = false → v a495 = false → v a993 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s34563 h x0 x1 t0 x2
theorem p663 (h : Rules v units) : v a421 = false → v a993 = false → False := by
  intro x0 x1
  have t0 : v a551 = false := force (fun z => s35750 h z)
  have t1 : v a531 = false := force (fun z => p9 h z)
  exact s34572 h x0 t1 t0 x1
theorem p664 (h : Rules v units) : v a421 = false → v a754 = false → False := by
  intro x0 x1
  have t0 : v a533 = false := force (fun z => p11 h z)
  exact s34623 h x0 t0 x1
theorem p665 (h : Rules v units) : v a459 = false → v a994 = false → v a538 = false → False := by
  intro x0 x1 x2
  have t0 : v a398 = false := force (fun z => p190 h z)
  exact s34654 h t0 x0 x2 x1
theorem p666 (h : Rules v units) : v a414 = false → v a548 = false → v a994 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s34682 h x0 t0 x1 x2
theorem p667 (h : Rules v units) : v a414 = false → v a549 = false → v a995 = false → False := by
  intro x0 x1 x2
  have t0 : v a513 = false := force (fun z => p39 h z)
  exact s34835 h x0 t0 x1 x2
theorem p668 (h : Rules v units) : v a421 = false → v a995 = false → v a553 = false → False := by
  intro x0 x1 x2
  have t0 : v a531 = false := force (fun z => p9 h z)
  exact s34847 h x0 t0 x2 x1
theorem p669 (h : Rules v units) : v a450 = false → v a511 = false → False := by
  intro x0 x1
  have t0 : v a760 = false := force (fun z => p30 h z)
  exact s34901 h x0 x1 t0
theorem p670 (h : Rules v units) : v a456 = false → v a526 = false → False := by
  intro x0 x1
  have t0 : v a760 = false := force (fun z => p30 h z)
  exact s34903 h x0 x1 t0
theorem p671 (h : Rules v units) : v a481 = true → v a882 = false → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s34953 h t0 x0 x1
theorem p672 (h : Rules v units) : v a467 = false → v a762 = false → False := by
  intro x0 x1
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s34982 h x0 t0 x1
theorem p673 (h : Rules v units) : v a482 = true → v a883 = false → False := by
  intro x0 x1
  have t0 : v a441 = true := force (fun z => s35745 h z)
  exact s35012 h t0 x0 x1
theorem p674 (h : Rules v units) : v a490 = false → v a541 = false → v a1010 = false → False := by
  intro x0 x1 x2
  have t0 : v a551 = false := force (fun z => s35750 h z)
  exact s35292 h x0 x1 t0 x2
theorem p675 (h : Rules v units) : v a511 = true → v a541 = true → False := by
  intro x0 x1
  have t0 : v a896 = false := force (fun z => p32 h z)
  exact s35457 h x0 x1 t0
theorem p676 (h : Rules v units) : v a512 = true → v a546 = true → False := by
  intro x0 x1
  have t0 : v a898 = false := force (fun z => p37 h z)
  exact s35499 h x0 x1 t0
theorem p677 (h : Rules v units) : v a552 = false → v a1018 = false → False := by
  intro x0 x1
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a531 = false := force (fun z => p9 h z)
  exact s35512 h t0 t1 x0 x1
theorem p678 (h : Rules v units) : v a521 = true → v a559 = true → False := by
  intro x0 x1
  have t0 : v a899 = false := force (fun z => p38 h z)
  exact s35553 h x0 x1 t0
theorem p679 (h : Rules v units) : v a523 = true → v a560 = true → False := by
  intro x0 x1
  have t0 : v a899 = false := force (fun z => p38 h z)
  exact s35555 h x0 x1 t0
theorem p680 (h : Rules v units) : v a547 = false → v a1019 = false → v a527 = false → False := by
  intro x0 x1 x2
  have t0 : v a505 = false := force (fun z => p0 h z)
  exact s35558 h t0 x2 x0 x1
theorem p681 (h : Rules v units) : v a553 = false → v a1019 = false → False := by
  intro x0 x1
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a531 = false := force (fun z => p9 h z)
  exact s35561 h t0 t1 x0 x1
theorem p682 (h : Rules v units) : v a556 = false → v a1019 = false → False := by
  intro x0 x1
  have t0 : v a506 = false := force (fun z => p1 h z)
  have t1 : v a533 = false := force (fun z => p11 h z)
  exact s35563 h t0 t1 x0 x1
theorem p683 (h : Rules v units) : v a559 = false → v a1019 = false → v a536 = false → False := by
  intro x0 x1 x2
  have t0 : v a507 = false := force (fun z => p2 h z)
  exact s35565 h t0 x2 x0 x1
theorem p684 (h : Rules v units) : v a552 = false → v a784 = false → False := by
  intro x0 x1
  have t0 : v a531 = false := force (fun z => p9 h z)
  exact s35613 h t0 x0 x1
theorem p685 (h : Rules v units) : v a553 = false → v a785 = false → False := by
  intro x0 x1
  have t0 : v a531 = false := force (fun z => p9 h z)
  exact s35638 h t0 x0 x1
theorem p686 (h : Rules v units) : v a983 = false → v a211 = true → v a406 = true → v a106 = true → v a361 = false → v a541 = true → v a275 = true → v a355 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have t0 : v a871 = true := force (fun z => p655 h x2 z)
  have t1 : v a751 = false := force (fun z => s34393 h t0 z)
  have t2 : v a882 = true := force (fun z => p671 h x8 z)
  have t3 : v a762 = false := force (fun z => s34945 h t2 z)
  have t4 : v a467 = true := force (fun z => p672 h z t3)
  have t5 : v a1 = true := force (fun z => p282 h z x8 x9)
  have t6 : v a198 = false := force (fun z => s14562 h t5 x3 z)
  have t7 : v a286 = true := force (fun z => p610 h t6 z)
  have t8 : v a400 = false := force (fun z => s17833 h t7 z t4)
  have t9 : v a199 = false := force (fun z => s14563 h t5 x3 z)
  have t10 : v a478 = true := force (fun z => p344 h z x8)
  have t11 : v a443 = true := force (fun z => p339 h z t10)
  have t12 : v a490 = false := force (fun z => s18713 h t11 z x5)
  have t13 : v a523 = false := force (fun z => p400 h x8 z)
  have t14 : v a111 = false := force (fun z => p354 h t5 z)
  have t15 : v a251 = true := force (fun z => s22611 h t14 z t13 x9)
  have t16 : v a600 = true := force (fun z => s31717 h t15 z)
  have t17 : v a960 = false := force (fun z => s31711 h t16 z)
  have t18 : v a554 = true := force (fun z => p542 h z x9)
  have t19 : v a468 = true := force (fun z => p300 h z x0 t1 t8 t9 x4 t12 x5 x6 x7 t17 t5 t18)
  have t20 : v a838 = true := force (fun z => p302 h x1 z x0 x2 x3 x5 x8 x9)
  have t21 : v a300 = false := force (fun z => s18004 h z t19 t18)
  have t22 : v a718 = false := force (fun z => s31421 h t20 z)
  exact s31436 h t9 t21 t22
theorem p687 (h : Rules v units) : v a406 = true → v a381 = false → v a106 = true → v a361 = false → v a541 = true → v a275 = true → v a355 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8
  have t0 : v a882 = true := force (fun z => p671 h x7 z)
  have t1 : v a762 = false := force (fun z => s34945 h t0 z)
  have t2 : v a467 = true := force (fun z => p672 h z t1)
  have t3 : v a1 = true := force (fun z => p282 h z x7 x8)
  have t4 : v a198 = false := force (fun z => s14562 h t3 x2 z)
  have t5 : v a286 = true := force (fun z => p610 h t4 z)
  have t6 : v a400 = false := force (fun z => s17833 h t5 z t2)
  have t7 : v a199 = false := force (fun z => s14563 h t3 x2 z)
  have t8 : v a523 = false := force (fun z => p400 h x7 z)
  have t9 : v a111 = false := force (fun z => p354 h t3 z)
  have t10 : v a251 = true := force (fun z => s22611 h t9 z t8 x8)
  have t11 : v a600 = true := force (fun z => s31717 h t10 z)
  have t12 : v a960 = false := force (fun z => s31711 h t11 z)
  have t13 : v a554 = true := force (fun z => p542 h z x8)
  have t14 : v a287 = false := force (fun z => p390 h z x0)
  have t15 : v a871 = true := force (fun z => p655 h x0 z)
  have t16 : v a751 = false := force (fun z => s34393 h t15 z)
  have t17 : v a107 = false := force (fun z => p303 h z t16 x1 x5 t12 t3 t13)
  have t18 : v a211 = true := force (fun z => p590 h z t17 x3)
  have t19 : v a983 = true := force (fun z => p686 h z t18 x0 x2 x3 x4 x5 x6 x7 x8)
  have t20 : v a623 = false := force (fun z => s33838 h z t19)
  have t21 : v a372 = false := force (fun z => s33842 h z t20)
  have t22 : v a212 = true := force (fun z => s24723 h z t21 t8 x8)
  have t23 : v a595 = true := force (fun z => s31243 h t22 z)
  have t24 : v a836 = true := force (fun z => p603 h t22 z)
  have t25 : v a955 = false := force (fun z => s31241 h t23 z)
  have t26 : v a716 = false := force (fun z => s31277 h t24 z)
  have t27 : v a405 = true := force (fun z => s31271 h t4 t14 z t25)
  have t28 : v a298 = true := force (fun z => s31290 h t7 z t26)
  have t29 : v a873 = true := force (fun z => s34509 h t27 x7 z)
  have t30 : v a300 = true := force (fun z => p318 h t28 z)
  have t31 : v a753 = false := force (fun z => s34488 h t29 z)
  have t32 : v a468 = false := force (fun z => s18004 h t30 z t13)
  exact s34506 h t6 t32 t31
theorem p688 (h : Rules v units) : v a211 = true → v a983 = false → v a287 = true → v a203 = false → v a199 = false → v a490 = false → v a541 = true → v a344 = false → v a1 = true → v a762 = false → v a554 = true → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  have t0 : v a714 = true := force (fun z => p597 h x4 z)
  have t1 : v a834 = false := force (fun z => s31218 h z t0)
  have t2 : v a496 = false := force (fun z => p408 h z x10)
  have t3 : v a107 = false := force (fun z => s14575 h x8 z x0)
  have t4 : v a209 = true := force (fun z => p588 h z t3 x7)
  have t5 : v a342 = false := force (fun z => s31230 h t4 z t1)
  have t6 : v a408 = true := force (fun z => s33912 h t5 z t2 x1)
  have t7 : v a495 = false := force (fun z => s17861 h x2 t6 z)
  have t8 : v a363 = true := force (fun z => p650 h t7 z x1)
  have t9 : v a838 = true := force (fun z => s31449 h x0 t8 z)
  have t10 : v a362 = true := force (fun z => s11355 h z t8 x5)
  have t11 : v a718 = false := force (fun z => s31421 h t9 z)
  have t12 : v a837 = true := force (fun z => s31360 h x0 t10 z)
  have t13 : v a326 = true := force (fun z => s31444 h x3 z t11)
  have t14 : v a717 = false := force (fun z => s31335 h t12 z)
  have t15 : v a542 = false := force (fun z => s18125 h t13 z x10)
  have t16 : v a299 = true := force (fun z => s31349 h x4 z t14)
  have t17 : v a462 = true := force (fun z => s34978 h z t15 x9)
  exact s17991 h t16 t17 x6
theorem p689 (h : Rules v units) : v a211 = false → v a406 = false → v a277 = true → v a993 = false → v a275 = true → v a960 = false → v a1 = true → v a496 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7
  have t0 : v a361 = false := force (fun z => p389 h x2 z)
  have t1 : v a107 = true := force (fun z => p590 h x0 z t0)
  have t2 : v a363 = true := force (fun z => s31864 h x0 z x7 x5)
  have t3 : v a209 = false := force (fun z => s14573 h x6 t1 z)
  have t4 : v a495 = false := force (fun z => s17741 h x2 t2 z)
  have t5 : v a342 = true := force (fun z => p613 h z x1 t3)
  have t6 : v a408 = true := force (fun z => p662 h z t4 x3)
  exact s17654 h x4 t5 t6
theorem p690 (h : Rules v units) : v a106 = true → v a277 = true → v a541 = true → v a275 = true → v a355 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6
  have t0 : v a361 = false := force (fun z => p389 h x1 z)
  have t1 : v a526 = false := force (fun z => p349 h z x2)
  have t2 : v a456 = true := force (fun z => p670 h z t1)
  have t3 : v a478 = true := force (fun z => p344 h z x5)
  have t4 : v a443 = true := force (fun z => p339 h z t3)
  have t5 : v a490 = false := force (fun z => s18713 h t4 z x2)
  have t6 : v a523 = false := force (fun z => p400 h x5 z)
  have t7 : v a343 = false := force (fun z => p386 h x3 z)
  have t8 : v a417 = true := force (fun z => s26187 h t7 z t6 x6)
  have t9 : v a633 = true := force (fun z => s34492 h t8 z)
  have t10 : v a993 = false := force (fun z => s34489 h t9 z)
  have t11 : v a421 = true := force (fun z => p663 h z t10)
  have t12 : v a344 = false := force (fun z => s17667 h x3 z t11)
  have t13 : v a1 = true := force (fun z => p282 h z x5 x6)
  have t14 : v a111 = false := force (fun z => p354 h t13 z)
  have t15 : v a251 = true := force (fun z => s22611 h t14 z t6 x6)
  have t16 : v a600 = true := force (fun z => s31717 h t15 z)
  have t17 : v a960 = false := force (fun z => s31711 h t16 z)
  have t18 : v a249 = true := force (fun z => p462 h t14 z)
  have t19 : v a598 = true := force (fun z => s31428 h t18 z)
  have t20 : v a958 = false := force (fun z => s31422 h t19 z)
  have t21 : v a882 = true := force (fun z => p671 h x5 z)
  have t22 : v a762 = false := force (fun z => s34945 h t21 z)
  have t23 : v a554 = true := force (fun z => p542 h z x6)
  have t24 : v a496 = false := force (fun z => p408 h z t23)
  have t25 : v a198 = false := force (fun z => s14562 h t13 x0 z)
  have t26 : v a199 = false := force (fun z => s14563 h t13 x0 z)
  have t27 : v a200 = false := force (fun z => s14564 h t13 x0 z)
  have t28 : v a203 = false := force (fun z => s14567 h t13 x0 z)
  have t29 : v a307 = true := force (fun z => s31504 h t27 z t5 t20)
  have t30 : v a280 = true := force (fun z => s9010 h x1 z t29)
  have t31 : v a381 = false := force (fun z => s17787 h t30 z x2)
  have t32 : v a406 = false := force (fun z => p687 h z t31 x0 t0 x2 x3 x4 x5 x6)
  have t33 : v a287 = true := force (fun z => p611 h z t32 t25)
  have t34 : v a211 = true := force (fun z => p689 h z t32 x1 t10 x3 t17 t13 t24)
  have t35 : v a983 = true := force (fun z => p688 h t34 z t33 t28 t26 t5 x2 t12 t13 t22 t23)
  have t36 : v a623 = false := force (fun z => s33838 h z t35)
  have t37 : v a372 = false := force (fun z => s33842 h z t36)
  have t38 : v a212 = true := force (fun z => s24723 h z t37 t6 x6)
  have t39 : v a134 = true := force (fun z => s23436 h z t37 t6 x6)
  have t40 : v a836 = true := force (fun z => p603 h t38 z)
  have t41 : v a823 = true := force (fun z => p580 h t39 z)
  have t42 : v a716 = false := force (fun z => s31277 h t40 z)
  have t43 : v a703 = false := force (fun z => s29487 h t41 z)
  have t44 : v a220 = true := force (fun z => p604 h z t42)
  have t45 : v a298 = true := force (fun z => s31290 h t26 z t42)
  have t46 : v a108 = false := force (fun z => s14584 h t13 z t44)
  have t47 : v a299 = true := force (fun z => s9764 h t45 z t2)
  have t48 : v a223 = true := force (fun z => s29501 h t46 z t43)
  have t49 : v a462 = false := force (fun z => s17991 h t47 z x2)
  have t50 : v a838 = true := force (fun z => s31463 h t48 t11 z)
  have t51 : v a542 = true := force (fun z => s34978 h t49 z t22)
  have t52 : v a718 = false := force (fun z => s31421 h t50 z)
  have t53 : v a326 = false := force (fun z => s18125 h z t51 t23)
  exact s31444 h t28 t53 t52
theorem p691 (h : Rules v units) : v a199 = false → v a983 = false → v a751 = false → v a106 = false → v a361 = false → v a490 = false → v a541 = true → v a275 = true → v a355 = false → v a960 = false → v a1 = true → v a762 = false → v a554 = true → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  have t0 : v a279 = true := force (fun z => p584 h x3 z)
  have t1 : v a376 = true := force (fun z => p651 h z x1)
  have t2 : v a850 = true := force (fun z => s32743 h t0 t1 z)
  have t3 : v a730 = false := force (fun z => s32726 h t2 z)
  have t4 : v a119 = false := force (fun z => p305 h x3 z)
  have t5 : v a526 = false := force (fun z => p349 h z x6)
  have t6 : v a456 = true := force (fun z => p670 h z t5)
  have t7 : v a467 = true := force (fun z => p672 h z x11)
  have t8 : v a941 = true := force (fun z => p576 h x0 x3 z)
  have t9 : v a298 = true := force (fun z => p586 h x0 z x3)
  have t10 : v a581 = false := force (fun z => s29393 h z t8)
  have t11 : v a300 = true := force (fun z => p318 h t9 z)
  have t12 : v a299 = true := force (fun z => s9764 h t9 z t6)
  have t13 : v a133 = false := force (fun z => s29396 h z t10)
  have t14 : v a468 = false := force (fun z => s18004 h t11 z x12)
  have t15 : v a462 = false := force (fun z => s17991 h t12 z x6)
  have t16 : v a3 = true := force (fun z => p564 h t13 z x4)
  have t17 : v a400 = true := force (fun z => p300 h t14 x1 x2 z x0 x4 x5 x6 x7 x8 x9 x10 x12)
  have t18 : v a542 = true := force (fun z => s34978 h t15 z x11)
  have t19 : v a2 = true := force (fun z => s107 h z t16 t4)
  have t20 : v a286 = false := force (fun z => s17833 h z t17 t7)
  have t21 : v a426 = false := force (fun z => s18665 h z t18 x12)
  have t22 : v a120 = true := force (fun z => p593 h z t20)
  have t23 : v a290 = true := force (fun z => s32756 h z t21 t3)
  exact s14654 h t19 t22 t23
theorem p692 (h : Rules v units) : v a203 = false → v a15 = false → v a362 = true → v a542 = false → v a381 = false → v a320 = true → v a106 = false → v a361 = false → v a523 = false → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have t0 : v a704 = true := force (fun z => s29584 h x6 x0 z)
  have t1 : v a202 = false := force (fun z => s6916 h z x0 x5)
  have t2 : v a690 = true := force (fun z => s27313 h x1 x0 z)
  have t3 : v a824 = false := force (fun z => s29573 h z t0)
  have t4 : v a689 = true := force (fun z => s27188 h x1 t1 z)
  have t5 : v a810 = false := force (fun z => s27285 h z t2)
  have t6 : v a133 = false := force (fun z => s29613 h z x2 t3)
  have t7 : v a809 = false := force (fun z => s27163 h z t4)
  have t8 : v a3 = true := force (fun z => p564 h t6 z x7)
  have t9 : v a7 = false := force (fun z => p551 h z t7)
  have t10 : v a136 = false := force (fun z => s27300 h t8 z t5)
  have t11 : v a173 = true := force (fun z => s19894 h t9 z x8 x9)
  have t12 : v a947 = true := force (fun z => s30313 h t10 x4 x3 z)
  have t13 : v a587 = true := force (fun z => s30092 h t11 z)
  exact s30085 h t13 t12
theorem p693 (h : Rules v units) : v a120 = false → v a365 = false → v a326 = false → v a108 = false → v a15 = false → v a546 = false → v a542 = false → v a289 = false → v a983 = false → v a221 = false → v a541 = true → v a275 = true → v a523 = false → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  have t0 : v a732 = true := force (fun z => s33012 h x2 x6 z)
  have t1 : v a852 = false := force (fun z => s32934 h z t0)
  have t2 : v a703 = true := force (fun z => s29511 h x0 x7 z)
  have t3 : v a823 = false := force (fun z => s29487 h z t2)
  have t4 : v a134 = false := force (fun z => p580 h z t3)
  have t5 : v a372 = true := force (fun z => s23436 h t4 z x12 x13)
  have t6 : v a278 = false := force (fun z => s32951 h z t5 t1)
  have t7 : v a928 = true := force (fun z => p550 h z t6 x4)
  have t8 : v a374 = true := force (fun z => p428 h z t6 x4)
  have t9 : v a568 = false := force (fun z => s27078 h z t7)
  have t10 : v a625 = true := force (fun z => s34131 h t8 z)
  have t11 : v a7 = false := force (fun z => s27079 h z t9)
  have t12 : v a985 = false := force (fun z => s34127 h t10 z)
  have t13 : v a173 = true := force (fun z => s19894 h t11 z x12 x13)
  have t14 : v a502 = true := force (fun z => s34312 h x1 z x13 t12)
  have t15 : v a587 = true := force (fun z => s30092 h t13 z)
  have t16 : v a947 = false := force (fun z => s30085 h t15 z)
  have t17 : v a410 = true := force (fun z => s30225 h x3 x9 z t16)
  have t18 : v a125 = true := force (fun z => s30285 h z x2 x6 t16)
  have t19 : v a874 = true := force (fun z => s34608 h t17 t14 z)
  have t20 : v a146 = true := force (fun z => s4385 h x0 t18 z)
  have t21 : v a754 = false := force (fun z => s34574 h t19 z)
  have t22 : v a426 = false := force (fun z => s16697 h t20 z x10)
  have t23 : v a427 = true := force (fun z => s34631 h z x5 t21)
  have t24 : v a345 = true := force (fun z => s33921 h z t22 x6 x8)
  exact s17673 h x11 t24 t23
theorem p694 (h : Rules v units) : v a462 = true → v a198 = true → v a199 = true → v a983 = false → v a221 = false → v a106 = false → v a277 = true → v a541 = true → v a275 = true → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  have t0 : v a523 = false := force (fun z => p400 h x9 z)
  have t1 : v a343 = false := force (fun z => p386 h x8 z)
  have t2 : v a417 = true := force (fun z => s26187 h t1 z t0 x10)
  have t3 : v a633 = true := force (fun z => s34492 h t2 z)
  have t4 : v a993 = false := force (fun z => s34489 h t3 z)
  have t5 : v a421 = true := force (fun z => p663 h z t4)
  have t6 : v a289 = false := force (fun z => s17007 h x1 z t5)
  have t7 : v a279 = true := force (fun z => p584 h x5 z)
  have t8 : v a526 = false := force (fun z => p349 h z x7)
  have t9 : v a376 = true := force (fun z => p651 h z x3)
  have t10 : v a375 = true := force (fun z => s11643 h z t9 t8)
  have t11 : v a280 = true := force (fun z => s9116 h t7 z t10)
  have t12 : v a381 = false := force (fun z => s17787 h t11 z x7)
  have t13 : v a849 = true := force (fun z => s32684 h t7 t10 z)
  have t14 : v a729 = false := force (fun z => s32668 h t13 z)
  have t15 : v a850 = true := force (fun z => s32743 h t7 t9 z)
  have t16 : v a730 = false := force (fun z => s32726 h t15 z)
  have t17 : v a320 = true := force (fun z => s9118 h t7 z t10)
  have t18 : v a119 = false := force (fun z => p305 h x5 z)
  have t19 : v a361 = false := force (fun z => p389 h x6 z)
  have t20 : v a478 = true := force (fun z => p344 h z x9)
  have t21 : v a443 = true := force (fun z => p339 h z t20)
  have t22 : v a490 = false := force (fun z => s18713 h t21 z x7)
  have t23 : v a1 = true := force (fun z => p282 h z x9 x10)
  have t24 : v a882 = true := force (fun z => p671 h x9 z)
  have t25 : v a762 = false := force (fun z => s34945 h t24 z)
  have t26 : v a467 = true := force (fun z => p672 h z t25)
  have t27 : v a554 = true := force (fun z => p542 h z x10)
  have t28 : v a542 = false := force (fun z => s18791 h x0 z t27)
  have t29 : v a463 = true := force (fun z => s13394 h x0 z t26)
  have t30 : v a552 = false := force (fun z => s18789 h x0 x7 z)
  have t31 : v a399 = false := force (fun z => s18531 h z x0 x7)
  have t32 : v a362 = true := force (fun z => s33946 h z t22 t28 x3)
  have t33 : v a559 = true := force (fun z => p541 h t30 z)
  have t34 : v a286 = true := force (fun z => s32687 h z t31 t14)
  have t35 : v a546 = false := force (fun z => s18796 h t29 z t33)
  have t36 : v a220 = true := force (fun z => s6648 h x2 z t34)
  have t37 : v a15 = false := force (fun z => s14936 h z x1 t34)
  have t38 : v a108 = false := force (fun z => s14584 h t23 z t36)
  have t39 : v a203 = true := force (fun z => p692 h z t37 t32 t28 t12 t17 x5 t19 t0 x10)
  have t40 : v a326 = false := force (fun z => s17127 h t39 z x7)
  have t41 : v a732 = true := force (fun z => s33012 h t40 t28 z)
  have t42 : v a852 = false := force (fun z => s32934 h z t41)
  have t43 : v a365 = false := force (fun z => s32949 h x6 z t42)
  have t44 : v a120 = true := force (fun z => p693 h z t43 t40 t38 t37 t35 t28 t6 x3 x4 x7 x8 t0 x10)
  have t45 : v a2 = false := force (fun z => s14650 h z t44 t34)
  have t46 : v a3 = false := force (fun z => s107 h t45 z t18)
  have t47 : v a133 = true := force (fun z => p564 h z t46 t19)
  have t48 : v a824 = true := force (fun z => s29613 h t47 t32 z)
  have t49 : v a704 = false := force (fun z => s29573 h t48 z)
  have t50 : v a224 = true := force (fun z => s29588 h t38 z t49)
  have t51 : v a426 = false := force (fun z => s17412 h t50 z x7)
  have t52 : v a290 = true := force (fun z => s32756 h z t51 t16)
  have t53 : v a753 = true := force (fun z => s34534 h t51 t28 z)
  have t54 : v a427 = false := force (fun z => s17013 h x1 t52 z)
  have t55 : v a873 = false := force (fun z => s34488 h z t53)
  have t56 : v a754 = true := force (fun z => s34631 h t54 t35 z)
  have t57 : v a405 = false := force (fun z => s34509 h z x9 t55)
  have t58 : v a874 = false := force (fun z => s34574 h z t56)
  have t59 : v a942 = true := force (fun z => s29475 h t38 x4 t57 z)
  have t60 : v a582 = false := force (fun z => s29430 h z t59)
  have t61 : v a134 = false := force (fun z => s29433 h z t60)
  have t62 : v a372 = true := force (fun z => s23436 h t61 z t0 x10)
  have t63 : v a7 = false := force (fun z => s227 h t46 z t61)
  have t64 : v a278 = false := force (fun z => s32951 h z t62 t42)
  have t65 : v a173 = true := force (fun z => s19894 h t63 z t0 x10)
  have t66 : v a374 = true := force (fun z => p428 h z t64 t37)
  have t67 : v a587 = true := force (fun z => s30092 h t65 z)
  have t68 : v a625 = true := force (fun z => s34131 h t66 z)
  have t69 : v a947 = false := force (fun z => s30085 h t67 z)
  have t70 : v a985 = false := force (fun z => s34127 h t68 z)
  have t71 : v a410 = true := force (fun z => s30225 h t38 x4 z t69)
  have t72 : v a502 = true := force (fun z => s34312 h t43 z x10 t70)
  exact s34608 h t71 t72 t58
theorem p695 (h : Rules v units) : v a198 = true → v a199 = true → v a983 = false → v a406 = true → v a106 = false → v a277 = true → v a541 = true → v a275 = true → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have t0 : v a279 = true := force (fun z => p584 h x4 z)
  have t1 : v a376 = true := force (fun z => p651 h z x2)
  have t2 : v a850 = true := force (fun z => s32743 h t0 t1 z)
  have t3 : v a730 = false := force (fun z => s32726 h t2 z)
  have t4 : v a871 = true := force (fun z => p655 h x3 z)
  have t5 : v a751 = false := force (fun z => s34393 h t4 z)
  have t6 : v a221 = false := force (fun z => p385 h z x3)
  have t7 : v a1 = true := force (fun z => p282 h z x8 x9)
  have t8 : v a882 = true := force (fun z => p671 h x8 z)
  have t9 : v a762 = false := force (fun z => s34945 h t8 z)
  have t10 : v a467 = true := force (fun z => p672 h z t9)
  have t11 : v a523 = false := force (fun z => p400 h x8 z)
  have t12 : v a554 = true := force (fun z => p542 h z x9)
  have t13 : v a462 = false := force (fun z => p694 h z x0 x1 x2 t6 x4 x5 x6 x7 x8 x9)
  have t14 : v a542 = true := force (fun z => s34978 h t13 z t9)
  have t15 : v a399 = true := force (fun z => s34407 h z t13 t5)
  have t16 : v a426 = false := force (fun z => s18665 h z t14 t12)
  have t17 : v a286 = false := force (fun z => s16985 h x0 z t15)
  have t18 : v a290 = true := force (fun z => s32756 h z t16 t3)
  have t19 : v a400 = true := force (fun z => p200 h t17 z t0 t11)
  have t20 : v a224 = true := force (fun z => s6678 h x0 z t18)
  have t21 : v a220 = false := force (fun z => s17338 h z t19 t10)
  have t22 : v a108 = false := force (fun z => s14588 h t7 z t20)
  exact p591 h t21 t22
theorem p696 (h : Rules v units) : v a983 = false → v a406 = true → v a277 = true → v a541 = true → v a275 = true → v a355 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7
  have t0 : v a871 = true := force (fun z => p655 h x1 z)
  have t1 : v a751 = false := force (fun z => s34393 h t0 z)
  have t2 : v a287 = false := force (fun z => p390 h z x1)
  have t3 : v a106 = false := force (fun z => p690 h z x2 x3 x4 x5 x6 x7)
  have t4 : v a279 = true := force (fun z => p584 h t3 z)
  have t5 : v a361 = false := force (fun z => p389 h x2 z)
  have t6 : v a523 = false := force (fun z => p400 h x6 z)
  have t7 : v a343 = false := force (fun z => p386 h x4 z)
  have t8 : v a417 = true := force (fun z => s26187 h t7 z t6 x7)
  have t9 : v a633 = true := force (fun z => s34492 h t8 z)
  have t10 : v a993 = false := force (fun z => s34489 h t9 z)
  have t11 : v a421 = true := force (fun z => p663 h z t10)
  have t12 : v a526 = false := force (fun z => p349 h z x3)
  have t13 : v a420 = true := force (fun z => s12603 h z t11 t12)
  have t14 : v a478 = true := force (fun z => p344 h z x6)
  have t15 : v a443 = true := force (fun z => p339 h z t14)
  have t16 : v a490 = false := force (fun z => s18713 h t15 z x3)
  have t17 : v a1 = true := force (fun z => p282 h z x6 x7)
  have t18 : v a111 = false := force (fun z => p354 h t17 z)
  have t19 : v a251 = true := force (fun z => s22611 h t18 z t6 x7)
  have t20 : v a600 = true := force (fun z => s31717 h t19 z)
  have t21 : v a960 = false := force (fun z => s31711 h t20 z)
  have t22 : v a882 = true := force (fun z => p671 h x6 z)
  have t23 : v a762 = false := force (fun z => s34945 h t22 z)
  have t24 : v a554 = true := force (fun z => p542 h z x7)
  have t25 : v a376 = true := force (fun z => p651 h z x0)
  have t26 : v a850 = true := force (fun z => s32743 h t4 t25 z)
  have t27 : v a730 = false := force (fun z => s32726 h t26 z)
  have t28 : v a199 = true := force (fun z => p691 h z x0 t1 t3 t5 t16 x3 x4 x5 t21 t17 t23 t24)
  have t29 : v a198 = false := force (fun z => p695 h z t28 x0 x1 t3 x2 x3 x4 x6 x7)
  have t30 : v a941 = true := force (fun z => s29420 h t3 t29 t2 z)
  have t31 : v a289 = true := force (fun z => p585 h z t29 t3)
  have t32 : v a405 = true := force (fun z => s21996 h t3 t29 t2 z)
  have t33 : v a581 = false := force (fun z => s29393 h z t30)
  have t34 : v a290 = true := force (fun z => s9476 h t31 z t13)
  have t35 : v a873 = true := force (fun z => s34509 h t32 x6 z)
  have t36 : v a133 = false := force (fun z => s29396 h z t33)
  have t37 : v a426 = false := force (fun z => s17907 h t34 z x3)
  have t38 : v a753 = false := force (fun z => s34488 h t35 z)
  have t39 : v a3 = true := force (fun z => p564 h t36 z t5)
  have t40 : v a542 = true := force (fun z => s34534 h t37 z t38)
  have t41 : v a462 = false := force (fun z => s18791 h z t40 t24)
  have t42 : v a299 = true := force (fun z => s32764 h z t41 t27)
  have t43 : v a399 = true := force (fun z => s34407 h z t41 t1)
  have t44 : v a15 = false := force (fun z => s14949 h z t28 t42)
  have t45 : v a341 = false := force (fun z => s17645 h x4 z t43)
  have t46 : v a685 = true := force (fun z => s26973 h t44 t29 z)
  have t47 : v a131 = true := force (fun z => p595 h z t45)
  have t48 : v a805 = false := force (fun z => s26960 h z t46)
  exact s26970 h t39 t47 t48
theorem p697 (h : Rules v units) : v a406 = true → v a277 = true → v a541 = true → v a275 = true → v a355 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6
  have t0 : v a106 = false := force (fun z => p690 h z x1 x2 x3 x4 x5 x6)
  have t1 : v a361 = false := force (fun z => p389 h x1 z)
  have t2 : v a523 = false := force (fun z => p400 h x5 z)
  have t3 : v a1 = true := force (fun z => p282 h z x5 x6)
  have t4 : v a111 = false := force (fun z => p354 h t3 z)
  have t5 : v a251 = true := force (fun z => s22611 h t4 z t2 x6)
  have t6 : v a600 = true := force (fun z => s31717 h t5 z)
  have t7 : v a960 = false := force (fun z => s31711 h t6 z)
  have t8 : v a255 = true := force (fun z => p629 h z t7)
  have t9 : v a526 = false := force (fun z => p349 h z x2)
  have t10 : v a254 = true := force (fun z => s8563 h z t8 t9)
  have t11 : v a554 = true := force (fun z => p542 h z x6)
  have t12 : v a221 = false := force (fun z => p385 h z x0)
  have t13 : v a287 = false := force (fun z => p390 h z x0)
  have t14 : v a871 = true := force (fun z => p655 h x0 z)
  have t15 : v a751 = false := force (fun z => s34393 h t14 z)
  have t16 : v a983 = true := force (fun z => p696 h z x0 x1 x2 x3 x4 x5 x6)
  have t17 : v a623 = false := force (fun z => s33838 h z t16)
  have t18 : v a372 = false := force (fun z => s33842 h z t17)
  have t19 : v a212 = true := force (fun z => s24723 h z t18 t2 x6)
  have t20 : v a278 = true := force (fun z => p498 h t18 z t2)
  have t21 : v a134 = true := force (fun z => s23436 h z t18 t2 x6)
  have t22 : v a836 = true := force (fun z => p603 h t19 z)
  have t23 : v a848 = true := force (fun z => p630 h t20 z)
  have t24 : v a3 = false := force (fun z => p355 h z t21)
  have t25 : v a582 = true := force (fun z => s29433 h t21 z)
  have t26 : v a823 = true := force (fun z => p580 h t21 z)
  have t27 : v a716 = false := force (fun z => s31277 h t22 z)
  have t28 : v a728 = false := force (fun z => s32631 h t23 z)
  have t29 : v a133 = true := force (fun z => p564 h z t24 t1)
  have t30 : v a942 = false := force (fun z => s29430 h t25 z)
  have t31 : v a703 = false := force (fun z => s29487 h t26 z)
  have t32 : v a220 = true := force (fun z => p604 h z t27)
  have t33 : v a286 = true := force (fun z => p631 h t28 z)
  have t34 : v a581 = true := force (fun z => s29396 h t29 z)
  have t35 : v a108 = false := force (fun z => s14584 h t3 z t32)
  have t36 : v a941 = false := force (fun z => s29393 h t34 z)
  have t37 : v a405 = true := force (fun z => s29475 h t35 t12 z t30)
  have t38 : v a223 = true := force (fun z => s29501 h t35 z t31)
  have t39 : v a198 = true := force (fun z => s29420 h t0 z t13 t36)
  have t40 : v a873 = true := force (fun z => s34509 h t37 x5 z)
  have t41 : v a224 = true := force (fun z => s7714 h t38 z t10)
  have t42 : v a399 = false := force (fun z => s16985 h t39 t33 z)
  have t43 : v a753 = false := force (fun z => s34488 h t40 z)
  have t44 : v a426 = false := force (fun z => s17412 h t41 z x2)
  have t45 : v a462 = true := force (fun z => s34407 h t42 z t15)
  have t46 : v a542 = true := force (fun z => s34534 h t44 z t43)
  exact s18791 h t45 t46 t11
theorem p698 (h : Rules v units) : v a199 = false → v a983 = false → v a406 = false → v a209 = true → v a106 = false → v a361 = false → v a541 = true → v a355 = false → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have t0 : v a279 = true := force (fun z => p584 h x4 z)
  have t1 : v a376 = true := force (fun z => p651 h z x1)
  have t2 : v a850 = true := force (fun z => s32743 h t0 t1 z)
  have t3 : v a730 = false := force (fun z => s32726 h t2 z)
  have t4 : v a119 = false := force (fun z => p305 h x4 z)
  have t5 : v a526 = false := force (fun z => p349 h z x6)
  have t6 : v a456 = true := force (fun z => p670 h z t5)
  have t7 : v a882 = true := force (fun z => p671 h x8 z)
  have t8 : v a762 = false := force (fun z => s34945 h t7 z)
  have t9 : v a467 = true := force (fun z => p672 h z t8)
  have t10 : v a523 = false := force (fun z => p400 h x8 z)
  have t11 : v a554 = true := force (fun z => p542 h z x9)
  have t12 : v a714 = true := force (fun z => p597 h x0 z)
  have t13 : v a941 = true := force (fun z => p576 h x0 x4 z)
  have t14 : v a298 = true := force (fun z => p586 h x0 z x4)
  have t15 : v a834 = false := force (fun z => s31218 h z t12)
  have t16 : v a581 = false := force (fun z => s29393 h z t13)
  have t17 : v a300 = true := force (fun z => p318 h t14 z)
  have t18 : v a299 = true := force (fun z => s9764 h t14 z t6)
  have t19 : v a342 = false := force (fun z => s31230 h x3 z t15)
  have t20 : v a133 = false := force (fun z => s29396 h z t16)
  have t21 : v a468 = false := force (fun z => s18004 h t17 z t11)
  have t22 : v a462 = false := force (fun z => s17991 h t18 z x6)
  have t23 : v a131 = true := force (fun z => p596 h t19 x2 z)
  have t24 : v a3 = true := force (fun z => p564 h t20 z x5)
  have t25 : v a703 = true := force (fun z => s29523 h t20 x5 z)
  have t26 : v a542 = true := force (fun z => s34978 h t22 z t8)
  have t27 : v a341 = false := force (fun z => s14705 h t24 t23 z)
  have t28 : v a134 = false := force (fun z => p355 h t24 z)
  have t29 : v a823 = false := force (fun z => s29487 h z t25)
  have t30 : v a426 = false := force (fun z => s18665 h z t26 t11)
  have t31 : v a400 = true := force (fun z => s33907 h t27 z t21 x1)
  have t32 : v a372 = true := force (fun z => s23436 h t28 z t10 x9)
  have t33 : v a161 = false := force (fun z => p583 h z t29)
  have t34 : v a290 = true := force (fun z => s32756 h z t30 t3)
  have t35 : v a220 = false := force (fun z => s17338 h z t31 t9)
  have t36 : v a286 = false := force (fun z => s17833 h z t31 t9)
  have t37 : v a198 = false := force (fun z => p53 h t34 z t21 t32 x9 x7 t9 t10 t18 x5 t4 t33 t35)
  exact p610 h t37 t36
theorem p699 (h : Rules v units) : v a542 = false → v a198 = true → v a983 = false → v a406 = false → v a106 = false → v a361 = false → v a490 = false → v a541 = true → v a275 = true → v a523 = false → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  have t0 : v a279 = true := force (fun z => p584 h x4 z)
  have t1 : v a376 = true := force (fun z => p651 h z x2)
  have t2 : v a850 = true := force (fun z => s32743 h t0 t1 z)
  have t3 : v a730 = false := force (fun z => s32726 h t2 z)
  have t4 : v a307 = true := force (fun z => s32770 h z x6 t3)
  have t5 : v a343 = false := force (fun z => p386 h x8 z)
  have t6 : v a417 = true := force (fun z => s26187 h t5 z x9 x10)
  have t7 : v a633 = true := force (fun z => s34492 h t6 z)
  have t8 : v a993 = false := force (fun z => s34489 h t7 z)
  have t9 : v a421 = true := force (fun z => p663 h z t8)
  have t10 : v a289 = false := force (fun z => s17007 h x1 z t9)
  have t11 : v a306 = false := force (fun z => s9367 h t10 z x3)
  have t12 : v a200 = true := force (fun z => p587 h t11 x4 z)
  have t13 : v a15 = false := force (fun z => s14957 h z t12 t4)
  have t14 : v a526 = false := force (fun z => p349 h z x7)
  have t15 : v a375 = true := force (fun z => s11643 h z t1 t14)
  have t16 : v a280 = true := force (fun z => s9116 h t0 z t15)
  have t17 : v a381 = false := force (fun z => s17787 h t16 z x7)
  have t18 : v a320 = true := force (fun z => s9118 h t0 z t15)
  have t19 : v a362 = true := force (fun z => s33946 h z x6 x0 x2)
  have t20 : v a407 = true := force (fun z => s34561 h z x6 x0 t8)
  have t21 : v a203 = true := force (fun z => p692 h z t13 t19 x0 t17 t18 x4 x5 x9 x10)
  have t22 : v a342 = false := force (fun z => s17653 h x8 z t20)
  have t23 : v a287 = false := force (fun z => s16993 h x1 z t20)
  have t24 : v a326 = false := force (fun z => s17127 h t21 z x7)
  have t25 : v a487 = true := force (fun z => s33910 h t22 x3 z x2)
  have t26 : v a728 = true := force (fun z => s32649 h t23 x3 z)
  have t27 : v a732 = true := force (fun z => s33012 h t24 x0 z)
  have t28 : v a538 = false := force (fun z => p405 h t25 z)
  have t29 : v a848 = false := force (fun z => s32631 h z t26)
  have t30 : v a852 = false := force (fun z => s32934 h z t27)
  have t31 : v a278 = false := force (fun z => p630 h z t29)
  have t32 : v a378 = false := force (fun z => s32953 h t0 z t30)
  have t33 : v a374 = true := force (fun z => p428 h z t31 t13)
  have t34 : v a985 = true := force (fun z => s34337 h t32 t28 x10 z)
  have t35 : v a625 = true := force (fun z => s34131 h t33 z)
  exact s34127 h t35 t34
theorem p700 (h : Rules v units) : v a287 = false → v a286 = true → v a109 = false → v a15 = false → v a200 = true → v a300 = false → v a983 = false → v a406 = false → v a279 = true → v a119 = false → v a277 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  have t0 : v a361 = false := force (fun z => p389 h x10 z)
  have t1 : v a554 = true := force (fun z => p542 h z x11)
  have t2 : v a496 = false := force (fun z => p408 h z t1)
  have t3 : v a120 = true := force (fun z => p594 h x0 x7 z)
  have t4 : v a342 = false := force (fun z => s8856 h x10 x0 z)
  have t5 : v a728 = true := force (fun z => s32649 h x0 x7 z)
  have t6 : v a2 = false := force (fun z => s14650 h z t3 x1)
  have t7 : v a487 = true := force (fun z => s33910 h t4 x7 z x6)
  have t8 : v a848 = false := force (fun z => s32631 h z t5)
  have t9 : v a3 = false := force (fun z => s107 h t6 z x9)
  have t10 : v a538 = false := force (fun z => p405 h t7 z)
  have t11 : v a278 = false := force (fun z => p630 h z t8)
  have t12 : v a133 = true := force (fun z => p564 h z t9 t0)
  have t13 : v a374 = true := force (fun z => p428 h z t11 x3)
  have t14 : v a625 = true := force (fun z => s34131 h t13 z)
  have t15 : v a985 = false := force (fun z => s34127 h t14 z)
  have t16 : v a378 = true := force (fun z => s34337 h z t10 x11 t15)
  have t17 : v a852 = true := force (fun z => s32953 h x8 t16 z)
  have t18 : v a732 = false := force (fun z => s32934 h t17 z)
  have t19 : v a468 = true := force (fun z => s32984 h x5 z t18)
  have t20 : v a308 = true := force (fun z => s32994 h z t2 t18)
  have t21 : v a234 = false := force (fun z => s17509 h z t19 t1)
  have t22 : v a495 = false := force (fun z => s17081 h x4 t20 z)
  have t23 : v a705 = true := force (fun z => s29713 h x2 t21 z)
  have t24 : v a363 = true := force (fun z => p650 h t22 z x6)
  have t25 : v a825 = false := force (fun z => s29695 h z t23)
  exact s29740 h t12 t24 t25
theorem p701 (h : Rules v units) : v a198 = true → v a199 = true → v a983 = false → v a406 = false → v a106 = false → v a277 = true → v a541 = true → v a275 = true → v a481 = true → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have t0 : v a882 = true := force (fun z => p671 h x8 z)
  have t1 : v a762 = false := force (fun z => s34945 h t0 z)
  have t2 : v a467 = true := force (fun z => p672 h z t1)
  have t3 : v a300 = false := force (fun z => s17053 h x1 z t2)
  have t4 : v a478 = true := force (fun z => p344 h z x8)
  have t5 : v a443 = true := force (fun z => p339 h z t4)
  have t6 : v a490 = false := force (fun z => s18713 h t5 z x6)
  have t7 : v a279 = true := force (fun z => p584 h x4 z)
  have t8 : v a376 = true := force (fun z => p651 h z x2)
  have t9 : v a850 = true := force (fun z => s32743 h t7 t8 z)
  have t10 : v a730 = false := force (fun z => s32726 h t9 z)
  have t11 : v a307 = true := force (fun z => s32770 h z t6 t10)
  have t12 : v a621 = true := force (fun z => s33699 h t8 z)
  have t13 : v a981 = false := force (fun z => s33694 h t12 z)
  have t14 : v a119 = false := force (fun z => p305 h x4 z)
  have t15 : v a361 = false := force (fun z => p389 h x5 z)
  have t16 : v a523 = false := force (fun z => p400 h x8 z)
  have t17 : v a343 = false := force (fun z => p386 h x7 z)
  have t18 : v a417 = true := force (fun z => s26187 h t17 z t16 x9)
  have t19 : v a633 = true := force (fun z => s34492 h t18 z)
  have t20 : v a993 = false := force (fun z => s34489 h t19 z)
  have t21 : v a421 = true := force (fun z => p663 h z t20)
  have t22 : v a1 = true := force (fun z => p282 h z x8 x9)
  have t23 : v a554 = true := force (fun z => p542 h z x9)
  have t24 : v a496 = false := force (fun z => p408 h z t23)
  have t25 : v a289 = false := force (fun z => s17007 h x0 z t21)
  have t26 : v a306 = false := force (fun z => s9367 h t25 z x3)
  have t27 : v a200 = true := force (fun z => p587 h t26 x4 z)
  have t28 : v a15 = false := force (fun z => s14957 h z t27 t11)
  have t29 : v a542 = true := force (fun z => p699 h z x0 x2 x3 x4 t15 t6 x6 x7 t16 x9)
  have t30 : v a462 = false := force (fun z => s18791 h z t29 t23)
  have t31 : v a426 = false := force (fun z => s18665 h z t29 t23)
  have t32 : v a299 = true := force (fun z => s32764 h z t30 t10)
  have t33 : v a290 = true := force (fun z => s32756 h z t31 t10)
  have t34 : v a233 = true := force (fun z => s6750 h x1 z t32)
  have t35 : v a224 = true := force (fun z => s6678 h x0 z t33)
  have t36 : v a109 = false := force (fun z => s14597 h t22 z t34)
  have t37 : v a108 = false := force (fun z => s14588 h t22 z t35)
  have t38 : v a701 = true := force (fun z => p571 h t36 z)
  have t39 : v a220 = true := force (fun z => p591 h z t37)
  have t40 : v a821 = false := force (fun z => s29392 h z t38)
  have t41 : v a400 = false := force (fun z => s17338 h t39 z t2)
  have t42 : v a286 = true := force (fun z => p200 h z t41 t7 t16)
  have t43 : v a287 = true := force (fun z => p700 h z t42 t36 t28 t27 t3 x2 x3 t7 t14 x5 x9)
  have t44 : v a407 = false := force (fun z => s16993 h x0 t43 z)
  have t45 : v a408 = false := force (fun z => s16994 h x0 t43 z)
  have t46 : v a120 = false := force (fun z => s29409 h z t43 t40)
  have t47 : v a342 = true := force (fun z => s33737 h z t44 t6 t13)
  have t48 : v a495 = true := force (fun z => p662 h t45 z t20)
  have t49 : v a2 = true := force (fun z => p560 h z t46 t25)
  have t50 : v a131 = false := force (fun z => s29413 h z t47 t40)
  have t51 : v a308 = false := force (fun z => s17081 h t27 z t48)
  have t52 : v a122 = false := force (fun z => s14671 h t49 z t11)
  have t53 : v a134 = false := force (fun z => s4811 h t50 z t17)
  have t54 : v a947 = true := force (fun z => s30276 h t52 t51 t24 z)
  have t55 : v a732 = true := force (fun z => s32994 h t51 t24 z)
  have t56 : v a372 = true := force (fun z => s23436 h t53 z t16 x9)
  have t57 : v a587 = false := force (fun z => s30085 h z t54)
  have t58 : v a852 = false := force (fun z => s32934 h z t55)
  have t59 : v a173 = false := force (fun z => s30092 h z t57)
  have t60 : v a278 = false := force (fun z => s32951 h z t56 t58)
  have t61 : v a7 = true := force (fun z => s19894 h z t59 t16 x9)
  have t62 : v a928 = true := force (fun z => p550 h z t60 t28)
  have t63 : v a568 = true := force (fun z => s27079 h t61 z)
  exact s27078 h t63 t62
theorem p702 (h : Rules v units) : v a542 = false → v a198 = false → v a983 = false → v a406 = false → v a106 = false → v a490 = false → v a541 = true → v a275 = true → v a523 = false → v a560 = false → False := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have t0 : v a343 = false := force (fun z => p386 h x7 z)
  have t1 : v a417 = true := force (fun z => s26187 h t0 z x8 x9)
  have t2 : v a633 = true := force (fun z => s34492 h t1 z)
  have t3 : v a993 = false := force (fun z => s34489 h t2 z)
  have t4 : v a421 = true := force (fun z => p663 h z t3)
  have t5 : v a526 = false := force (fun z => p349 h z x6)
  have t6 : v a420 = true := force (fun z => s12603 h z t4 t5)
  have t7 : v a289 = true := force (fun z => p585 h z x1 x4)
  have t8 : v a290 = true := force (fun z => s9476 h t7 z t6)
  have t9 : v a426 = false := force (fun z => s17907 h t8 z x6)
  have t10 : v a279 = true := force (fun z => p584 h x4 z)
  have t11 : v a376 = true := force (fun z => p651 h z x2)
  have t12 : v a850 = true := force (fun z => s32743 h t10 t11 z)
  have t13 : v a730 = false := force (fun z => s32726 h t12 z)
  have t14 : v a307 = true := force (fun z => s32770 h z x5 t13)
  have t15 : v a407 = true := force (fun z => s34561 h z x5 x0 t3)
  have t16 : v a345 = true := force (fun z => s33921 h z t9 x0 x2)
  have t17 : v a342 = false := force (fun z => s17653 h x7 z t15)
  have t18 : v a131 = true := force (fun z => p596 h t17 x3 z)
  have t19 : v a487 = true := force (fun z => s33910 h t17 x3 z x2)
  have t20 : v a824 = true := force (fun z => s29609 h t18 t16 z)
  have t21 : v a538 = false := force (fun z => p405 h t19 z)
  have t22 : v a704 = false := force (fun z => s29573 h t20 z)
  have t23 : v a203 = true := force (fun z => s29584 h x4 z t22)
  have t24 : v a326 = false := force (fun z => s17127 h t23 z x6)
  have t25 : v a732 = true := force (fun z => s33012 h t24 x0 z)
  have t26 : v a852 = false := force (fun z => s32934 h z t25)
  have t27 : v a288 = false := force (fun z => s32965 h z t1 t26)
  have t28 : v a378 = false := force (fun z => s32953 h t10 z t26)
  have t29 : v a306 = false := force (fun z => s32989 h z t19 t26)
  have t30 : v a942 = true := force (fun z => s29468 h x4 x1 t27 z)
  have t31 : v a985 = true := force (fun z => s34337 h t28 t21 x9 z)
  have t32 : v a200 = true := force (fun z => p587 h t29 x4 z)
  have t33 : v a582 = false := force (fun z => s29430 h z t30)
  have t34 : v a625 = false := force (fun z => s34127 h z t31)
  have t35 : v a15 = false := force (fun z => s14957 h z t32 t14)
  have t36 : v a134 = false := force (fun z => s29433 h z t33)
  have t37 : v a374 = false := force (fun z => s34131 h z t34)
  have t38 : v a372 = true := force (fun z => s23436 h t36 z x8 x9)
  have t39 : v a278 = true := force (fun z => p428 h t37 z t35)
  exact s32951 h t39 t38 t26
end W386H1FT
