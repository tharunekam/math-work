import W40SemanticBase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace W40LeafSemantic
open W40Rules W40Atoms W40Coloring
namespace Proof_n00039
def units : List W40Rules.Unit := [((6, 7, 8), false), ((7, 8, 9), false), ((5, 6, 7), true), ((8, 9, 10), true), ((12, 13, 14), true), ((10, 11, 12), true), ((0, 1, 2), false), ((5, 7, 8), false), ((8, 9, 12), false)]
abbrev a1 (h : Coloring) : Prop := atomValue h (color 0 1 2) = true
abbrev a2 (h : Coloring) : Prop := atomValue h (color 0 1 3) = true
abbrev a3 (h : Coloring) : Prop := atomValue h (color 0 1 4) = true
abbrev a4 (h : Coloring) : Prop := atomValue h (color 0 1 5) = true
abbrev a16 (h : Coloring) : Prop := atomValue h (color 0 2 4) = true
abbrev a17 (h : Coloring) : Prop := atomValue h (color 0 2 5) = true
abbrev a29 (h : Coloring) : Prop := atomValue h (color 0 3 5) = true
abbrev a40 (h : Coloring) : Prop := atomValue h (color 0 4 5) = true
abbrev a51 (h : Coloring) : Prop := atomValue h (color 0 5 6) = true
abbrev a106 (h : Coloring) : Prop := atomValue h (color 1 2 3) = true
abbrev a107 (h : Coloring) : Prop := atomValue h (color 1 2 4) = true
abbrev a108 (h : Coloring) : Prop := atomValue h (color 1 2 5) = true
abbrev a110 (h : Coloring) : Prop := atomValue h (color 1 2 7) = true
abbrev a111 (h : Coloring) : Prop := atomValue h (color 1 2 8) = true
abbrev a123 (h : Coloring) : Prop := atomValue h (color 1 3 8) = true
abbrev a124 (h : Coloring) : Prop := atomValue h (color 1 3 9) = true
abbrev a133 (h : Coloring) : Prop := atomValue h (color 1 4 7) = true
abbrev a134 (h : Coloring) : Prop := atomValue h (color 1 4 8) = true
abbrev a135 (h : Coloring) : Prop := atomValue h (color 1 4 9) = true
abbrev a142 (h : Coloring) : Prop := atomValue h (color 1 5 6) = true
abbrev a147 (h : Coloring) : Prop := atomValue h (color 1 5 11) = true
abbrev a161 (h : Coloring) : Prop := atomValue h (color 1 7 8) = true
abbrev a197 (h : Coloring) : Prop := atomValue h (color 2 3 4) = true
abbrev a198 (h : Coloring) : Prop := atomValue h (color 2 3 5) = true
abbrev a199 (h : Coloring) : Prop := atomValue h (color 2 3 6) = true
abbrev a200 (h : Coloring) : Prop := atomValue h (color 2 3 7) = true
abbrev a209 (h : Coloring) : Prop := atomValue h (color 2 4 5) = true
abbrev a210 (h : Coloring) : Prop := atomValue h (color 2 4 6) = true
abbrev a211 (h : Coloring) : Prop := atomValue h (color 2 4 7) = true
abbrev a212 (h : Coloring) : Prop := atomValue h (color 2 4 8) = true
abbrev a220 (h : Coloring) : Prop := atomValue h (color 2 5 6) = true
abbrev a225 (h : Coloring) : Prop := atomValue h (color 2 5 11) = true
abbrev a227 (h : Coloring) : Prop := atomValue h (color 2 5 13) = true
abbrev a239 (h : Coloring) : Prop := atomValue h (color 2 7 8) = true
abbrev a242 (h : Coloring) : Prop := atomValue h (color 2 7 11) = true
abbrev a247 (h : Coloring) : Prop := atomValue h (color 2 8 9) = true
abbrev a277 (h : Coloring) : Prop := atomValue h (color 3 4 7) = true
abbrev a278 (h : Coloring) : Prop := atomValue h (color 3 4 8) = true
abbrev a279 (h : Coloring) : Prop := atomValue h (color 3 4 9) = true
abbrev a286 (h : Coloring) : Prop := atomValue h (color 3 5 6) = true
abbrev a291 (h : Coloring) : Prop := atomValue h (color 3 5 11) = true
abbrev a293 (h : Coloring) : Prop := atomValue h (color 3 5 13) = true
abbrev a300 (h : Coloring) : Prop := atomValue h (color 3 6 11) = true
abbrev a305 (h : Coloring) : Prop := atomValue h (color 3 7 8) = true
abbrev a308 (h : Coloring) : Prop := atomValue h (color 3 7 11) = true
abbrev a313 (h : Coloring) : Prop := atomValue h (color 3 8 9) = true
abbrev a320 (h : Coloring) : Prop := atomValue h (color 3 9 10) = true
abbrev a321 (h : Coloring) : Prop := atomValue h (color 3 9 11) = true
abbrev a322 (h : Coloring) : Prop := atomValue h (color 3 9 12) = true
abbrev a341 (h : Coloring) : Prop := atomValue h (color 4 5 6) = true
abbrev a346 (h : Coloring) : Prop := atomValue h (color 4 5 11) = true
abbrev a348 (h : Coloring) : Prop := atomValue h (color 4 5 13) = true
abbrev a355 (h : Coloring) : Prop := atomValue h (color 4 6 11) = true
abbrev a360 (h : Coloring) : Prop := atomValue h (color 4 7 8) = true
abbrev a361 (h : Coloring) : Prop := atomValue h (color 4 7 9) = true
abbrev a362 (h : Coloring) : Prop := atomValue h (color 4 7 10) = true
abbrev a363 (h : Coloring) : Prop := atomValue h (color 4 7 11) = true
abbrev a364 (h : Coloring) : Prop := atomValue h (color 4 7 12) = true
abbrev a368 (h : Coloring) : Prop := atomValue h (color 4 8 9) = true
abbrev a369 (h : Coloring) : Prop := atomValue h (color 4 8 10) = true
abbrev a375 (h : Coloring) : Prop := atomValue h (color 4 9 10) = true
abbrev a376 (h : Coloring) : Prop := atomValue h (color 4 9 11) = true
abbrev a377 (h : Coloring) : Prop := atomValue h (color 4 9 12) = true
abbrev a396 (h : Coloring) : Prop := atomValue h (color 5 6 7) = true
abbrev a400 (h : Coloring) : Prop := atomValue h (color 5 6 11) = true
abbrev a405 (h : Coloring) : Prop := atomValue h (color 5 7 8) = true
abbrev a406 (h : Coloring) : Prop := atomValue h (color 5 7 9) = true
abbrev a407 (h : Coloring) : Prop := atomValue h (color 5 7 10) = true
abbrev a431 (h : Coloring) : Prop := atomValue h (color 5 11 12) = true
abbrev a438 (h : Coloring) : Prop := atomValue h (color 5 13 14) = true
abbrev a439 (h : Coloring) : Prop := atomValue h (color 5 13 15) = true
abbrev a441 (h : Coloring) : Prop := atomValue h (color 6 7 8) = true
abbrev a467 (h : Coloring) : Prop := atomValue h (color 6 11 12) = true
abbrev a468 (h : Coloring) : Prop := atomValue h (color 6 11 13) = true
abbrev a477 (h : Coloring) : Prop := atomValue h (color 7 8 9) = true
abbrev a478 (h : Coloring) : Prop := atomValue h (color 7 8 10) = true
abbrev a480 (h : Coloring) : Prop := atomValue h (color 7 8 12) = true
abbrev a484 (h : Coloring) : Prop := atomValue h (color 7 9 10) = true
abbrev a485 (h : Coloring) : Prop := atomValue h (color 7 9 11) = true
abbrev a490 (h : Coloring) : Prop := atomValue h (color 7 10 11) = true
abbrev a491 (h : Coloring) : Prop := atomValue h (color 7 10 12) = true
abbrev a493 (h : Coloring) : Prop := atomValue h (color 7 10 14) = true
abbrev a495 (h : Coloring) : Prop := atomValue h (color 7 11 12) = true
abbrev a496 (h : Coloring) : Prop := atomValue h (color 7 11 13) = true
abbrev a499 (h : Coloring) : Prop := atomValue h (color 7 12 13) = true
abbrev a505 (h : Coloring) : Prop := atomValue h (color 8 9 10) = true
abbrev a506 (h : Coloring) : Prop := atomValue h (color 8 9 11) = true
abbrev a507 (h : Coloring) : Prop := atomValue h (color 8 9 12) = true
abbrev a511 (h : Coloring) : Prop := atomValue h (color 8 10 11) = true
abbrev a512 (h : Coloring) : Prop := atomValue h (color 8 10 12) = true
abbrev a514 (h : Coloring) : Prop := atomValue h (color 8 10 14) = true
abbrev a526 (h : Coloring) : Prop := atomValue h (color 9 10 11) = true
abbrev a529 (h : Coloring) : Prop := atomValue h (color 9 10 14) = true
abbrev a531 (h : Coloring) : Prop := atomValue h (color 9 11 12) = true
abbrev a535 (h : Coloring) : Prop := atomValue h (color 9 12 13) = true
abbrev a541 (h : Coloring) : Prop := atomValue h (color 10 11 12) = true
abbrev a550 (h : Coloring) : Prop := atomValue h (color 10 14 15) = true
abbrev a551 (h : Coloring) : Prop := atomValue h (color 11 12 13) = true
abbrev a554 (h : Coloring) : Prop := atomValue h (color 11 13 14) = true
abbrev a557 (h : Coloring) : Prop := atomValue h (color 12 13 14) = true
abbrev a558 (h : Coloring) : Prop := atomValue h (color 12 13 15) = true
abbrev a560 (h : Coloring) : Prop := atomValue h (color 13 14 15) = true
abbrev a583 (h : Coloring) : Prop := atomValue h (auxiliary 1 0 6) = true
abbrev a584 (h : Coloring) : Prop := atomValue h (auxiliary 4 0 6) = true
abbrev a585 (h : Coloring) : Prop := atomValue h (auxiliary 3 0 7) = true
abbrev a586 (h : Coloring) : Prop := atomValue h (auxiliary 2 0 7) = true
abbrev a589 (h : Coloring) : Prop := atomValue h (auxiliary 3 0 8) = true
abbrev a590 (h : Coloring) : Prop := atomValue h (auxiliary 2 0 8) = true
abbrev a657 (h : Coloring) : Prop := atomValue h (auxiliary 3 1 11) = true
abbrev a658 (h : Coloring) : Prop := atomValue h (auxiliary 2 1 11) = true
abbrev a659 (h : Coloring) : Prop := atomValue h (auxiliary 1 1 11) = true
abbrev a660 (h : Coloring) : Prop := atomValue h (auxiliary 4 1 11) = true
abbrev a693 (h : Coloring) : Prop := atomValue h (auxiliary 3 2 7) = true
abbrev a694 (h : Coloring) : Prop := atomValue h (auxiliary 2 2 7) = true
abbrev a709 (h : Coloring) : Prop := atomValue h (auxiliary 3 2 11) = true
abbrev a710 (h : Coloring) : Prop := atomValue h (auxiliary 2 2 11) = true
abbrev a711 (h : Coloring) : Prop := atomValue h (auxiliary 1 2 11) = true
abbrev a712 (h : Coloring) : Prop := atomValue h (auxiliary 4 2 11) = true
abbrev a719 (h : Coloring) : Prop := atomValue h (auxiliary 1 2 13) = true
abbrev a720 (h : Coloring) : Prop := atomValue h (auxiliary 4 2 13) = true
abbrev a757 (h : Coloring) : Prop := atomValue h (auxiliary 3 3 11) = true
abbrev a758 (h : Coloring) : Prop := atomValue h (auxiliary 2 3 11) = true
abbrev a759 (h : Coloring) : Prop := atomValue h (auxiliary 1 3 11) = true
abbrev a760 (h : Coloring) : Prop := atomValue h (auxiliary 4 3 11) = true
abbrev a761 (h : Coloring) : Prop := atomValue h (auxiliary 3 3 12) = true
abbrev a762 (h : Coloring) : Prop := atomValue h (auxiliary 2 3 12) = true
abbrev a767 (h : Coloring) : Prop := atomValue h (auxiliary 1 3 13) = true
abbrev a768 (h : Coloring) : Prop := atomValue h (auxiliary 4 3 13) = true
abbrev a803 (h : Coloring) : Prop := atomValue h (auxiliary 1 4 11) = true
abbrev a804 (h : Coloring) : Prop := atomValue h (auxiliary 4 4 11) = true
abbrev a811 (h : Coloring) : Prop := atomValue h (auxiliary 1 4 13) = true
abbrev a812 (h : Coloring) : Prop := atomValue h (auxiliary 4 4 13) = true
abbrev a843 (h : Coloring) : Prop := atomValue h (auxiliary 1 5 11) = true
abbrev a844 (h : Coloring) : Prop := atomValue h (auxiliary 4 5 11) = true
abbrev a847 (h : Coloring) : Prop := atomValue h (auxiliary 1 5 12) = true
abbrev a848 (h : Coloring) : Prop := atomValue h (auxiliary 4 5 12) = true
abbrev a855 (h : Coloring) : Prop := atomValue h (auxiliary 1 5 14) = true
abbrev a856 (h : Coloring) : Prop := atomValue h (auxiliary 4 5 14) = true
abbrev a859 (h : Coloring) : Prop := atomValue h (auxiliary 1 5 15) = true
abbrev a860 (h : Coloring) : Prop := atomValue h (auxiliary 4 5 15) = true
abbrev a883 (h : Coloring) : Prop := atomValue h (auxiliary 1 6 12) = true
abbrev a884 (h : Coloring) : Prop := atomValue h (auxiliary 4 6 12) = true
abbrev a913 (h : Coloring) : Prop := atomValue h (auxiliary 3 7 12) = true
abbrev a914 (h : Coloring) : Prop := atomValue h (auxiliary 2 7 12) = true
abbrev a921 (h : Coloring) : Prop := atomValue h (auxiliary 3 7 14) = true
abbrev a922 (h : Coloring) : Prop := atomValue h (auxiliary 2 7 14) = true
abbrev a925 (h : Coloring) : Prop := atomValue h (auxiliary 3 7 15) = true
abbrev a926 (h : Coloring) : Prop := atomValue h (auxiliary 2 7 15) = true
abbrev a977 (h : Coloring) : Prop := atomValue h (auxiliary 3 9 15) = true
abbrev a978 (h : Coloring) : Prop := atomValue h (auxiliary 2 9 15) = true
section
variable (h : Coloring) (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
include h hp hn hu
theorem c1 : (a110 h) → (¬ a111 h) → (a161 h) → False :=
  sound hp hn hu (.packet 1 2 7 8 0 true) (by decide)
theorem c2 : (a133 h) → (¬ a134 h) → (a161 h) → False :=
  sound hp hn hu (.packet 1 4 7 8 0 true) (by decide)
theorem c3 : (a277 h) → (¬ a278 h) → (a305 h) → False :=
  sound hp hn hu (.packet 3 4 7 8 0 true) (by decide)
theorem c4 : (a321 h) → (¬ a322 h) → (a531 h) → False :=
  sound hp hn hu (.packet 3 9 11 12 1 true) (by decide)
theorem c5 : (a376 h) → (¬ a377 h) → (a531 h) → False :=
  sound hp hn hu (.packet 4 9 11 12 1 true) (by decide)
theorem c6 : (¬ a405 h) → (a406 h) → (¬ a477 h) → False :=
  sound hp hn hu (.packet 5 7 8 9 1 false) (by decide)
theorem c7 : (¬ a405 h) → (a407 h) → (¬ a478 h) → False :=
  sound hp hn hu (.packet 5 7 8 10 1 false) (by decide)
theorem c8 : (¬ a467 h) → (a468 h) → (¬ a551 h) → False :=
  sound hp hn hu (.packet 6 11 12 13 1 false) (by decide)
theorem c9 : (¬ a477 h) → (a480 h) → (¬ a507 h) → False :=
  sound hp hn hu (.packet 7 8 9 12 1 false) (by decide)
theorem c10 : (¬ a480 h) → (a491 h) → (¬ a512 h) → False :=
  sound hp hn hu (.packet 7 8 10 12 3 false) (by decide)
theorem c11 : (a490 h) → (¬ a491 h) → (a541 h) → False :=
  sound hp hn hu (.packet 7 10 11 12 1 true) (by decide)
theorem c12 : (a505 h) → (¬ a507 h) → (a512 h) → False :=
  sound hp hn hu (.packet 8 9 10 12 0 true) (by decide)
theorem c13 : (a506 h) → (¬ a507 h) → (a531 h) → False :=
  sound hp hn hu (.packet 8 9 11 12 1 true) (by decide)
theorem c14 : (a511 h) → (¬ a512 h) → (a541 h) → False :=
  sound hp hn hu (.packet 8 10 11 12 1 true) (by decide)
theorem c15 : (¬ a531 h) → (a535 h) → (¬ a551 h) → False :=
  sound hp hn hu (.packet 9 11 12 13 2 false) (by decide)
theorem c16 : (a2 h) → (a124 h) → (a320 h) → False :=
  sound hp hn hu (.noTrue5 0 1 3 9 10) (by decide)
theorem c17 : (a3 h) → (a135 h) → (a375 h) → False :=
  sound hp hn hu (.noTrue5 0 1 4 9 10) (by decide)
theorem c18 : (a4 h) → (a142 h) → (a396 h) → False :=
  sound hp hn hu (.noTrue5 0 1 5 6 7) (by decide)
theorem c19 : (a17 h) → (a220 h) → (a396 h) → False :=
  sound hp hn hu (.noTrue5 0 2 5 6 7) (by decide)
theorem c20 : (a29 h) → (a286 h) → (a396 h) → False :=
  sound hp hn hu (.noTrue5 0 3 5 6 7) (by decide)
theorem c21 : (a40 h) → (a341 h) → (a396 h) → False :=
  sound hp hn hu (.noTrue5 0 4 5 6 7) (by decide)
theorem c22 : (a106 h) → (a197 h) → (a278 h) → False :=
  sound hp hn hu (.noTrue5 1 2 3 4 8) (by decide)
theorem c23 : (a106 h) → (a197 h) → (a279 h) → False :=
  sound hp hn hu (.noTrue5 1 2 3 4 9) (by decide)
theorem c24 : (a106 h) → (a200 h) → (a305 h) → False :=
  sound hp hn hu (.noTrue5 1 2 3 7 8) (by decide)
theorem c25 : (a107 h) → (a211 h) → (a360 h) → False :=
  sound hp hn hu (.noTrue5 1 2 4 7 8) (by decide)
theorem c26 : (a108 h) → (a220 h) → (a396 h) → False :=
  sound hp hn hu (.noTrue5 1 2 5 6 7) (by decide)
theorem c27 : (a110 h) → (a239 h) → (a478 h) → False :=
  sound hp hn hu (.noTrue5 1 2 7 8 10) (by decide)
theorem c28 : (a111 h) → (a247 h) → (a505 h) → False :=
  sound hp hn hu (.noTrue5 1 2 8 9 10) (by decide)
theorem c29 : (a123 h) → (a313 h) → (a505 h) → False :=
  sound hp hn hu (.noTrue5 1 3 8 9 10) (by decide)
theorem c30 : (a134 h) → (a368 h) → (a505 h) → False :=
  sound hp hn hu (.noTrue5 1 4 8 9 10) (by decide)
theorem c31 : (a198 h) → (a286 h) → (a396 h) → False :=
  sound hp hn hu (.noTrue5 2 3 5 6 7) (by decide)
theorem c32 : (a209 h) → (a341 h) → (a396 h) → False :=
  sound hp hn hu (.noTrue5 2 4 5 6 7) (by decide)
theorem c33 : (a277 h) → (a361 h) → (a484 h) → False :=
  sound hp hn hu (.noTrue5 3 4 7 9 10) (by decide)
theorem c34 : (a277 h) → (a362 h) → (a493 h) → False :=
  sound hp hn hu (.noTrue5 3 4 7 10 14) (by decide)
theorem c35 : (a277 h) → (a363 h) → (a495 h) → False :=
  sound hp hn hu (.noTrue5 3 4 7 11 12) (by decide)
theorem c36 : (a278 h) → (a368 h) → (a505 h) → False :=
  sound hp hn hu (.noTrue5 3 4 8 9 10) (by decide)
theorem c37 : (a313 h) → (a505 h) → (a529 h) → False :=
  sound hp hn hu (.noTrue5 3 8 9 10 14) (by decide)
theorem c38 : (a322 h) → (a535 h) → (a557 h) → False :=
  sound hp hn hu (.noTrue5 3 9 12 13 14) (by decide)
theorem c39 : (a368 h) → (a505 h) → (a529 h) → False :=
  sound hp hn hu (.noTrue5 4 8 9 10 14) (by decide)
theorem c40 : (a369 h) → (a514 h) → (a550 h) → False :=
  sound hp hn hu (.noTrue5 4 8 10 14 15) (by decide)
theorem c41 : (a377 h) → (a535 h) → (a557 h) → False :=
  sound hp hn hu (.noTrue5 4 9 12 13 14) (by decide)
theorem c42 : (a505 h) → (a526 h) → (a541 h) → False :=
  sound hp hn hu (.noTrue5 8 9 10 11 12) (by decide)
theorem c43 : (a505 h) → (a529 h) → (a550 h) → False :=
  sound hp hn hu (.noTrue5 8 9 10 14 15) (by decide)
theorem c44 : (a535 h) → (a557 h) → (a560 h) → False :=
  sound hp hn hu (.noTrue5 9 12 13 14 15) (by decide)
theorem c45 : (a541 h) → (a551 h) → (a557 h) → False :=
  sound hp hn hu (.noTrue5 10 11 12 13 14) (by decide)
theorem c46 : (¬ a1 h) → (¬ a106 h) → (¬ a198 h) → (¬ a293 h) → False :=
  sound hp hn hu (.noFalse6 0 1 2 3 5 13) (by decide)
theorem c47 : (¬ a1 h) → (¬ a107 h) → (¬ a209 h) → (¬ a348 h) → False :=
  sound hp hn hu (.noFalse6 0 1 2 4 5 13) (by decide)
theorem c48 : (¬ a1 h) → (¬ a108 h) → (¬ a227 h) → (¬ a439 h) → False :=
  sound hp hn hu (.noFalse6 0 1 2 5 13 15) (by decide)
theorem c49 : (¬ a4 h) → (¬ a147 h) → (¬ a431 h) → (¬ a551 h) → False :=
  sound hp hn hu (.noFalse6 0 1 5 11 12 13) (by decide)
theorem c50 : (¬ a17 h) → (¬ a225 h) → (¬ a431 h) → (¬ a551 h) → False :=
  sound hp hn hu (.noFalse6 0 2 5 11 12 13) (by decide)
theorem c51 : (¬ a17 h) → (¬ a227 h) → (¬ a438 h) → (¬ a560 h) → False :=
  sound hp hn hu (.noFalse6 0 2 5 13 14 15) (by decide)
theorem c52 : (¬ a29 h) → (¬ a291 h) → (¬ a431 h) → (¬ a551 h) → False :=
  sound hp hn hu (.noFalse6 0 3 5 11 12 13) (by decide)
theorem c53 : (¬ a40 h) → (¬ a346 h) → (¬ a431 h) → (¬ a551 h) → False :=
  sound hp hn hu (.noFalse6 0 4 5 11 12 13) (by decide)
theorem c54 : (¬ a51 h) → (¬ a400 h) → (¬ a467 h) → (¬ a551 h) → False :=
  sound hp hn hu (.noFalse6 0 5 6 11 12 13) (by decide)
theorem c55 : (¬ a142 h) → (¬ a400 h) → (¬ a467 h) → (¬ a551 h) → False :=
  sound hp hn hu (.noFalse6 1 5 6 11 12 13) (by decide)
theorem c56 : (¬ a220 h) → (¬ a400 h) → (¬ a467 h) → (¬ a551 h) → False :=
  sound hp hn hu (.noFalse6 2 5 6 11 12 13) (by decide)
theorem c57 : (¬ a286 h) → (¬ a400 h) → (¬ a467 h) → (¬ a551 h) → False :=
  sound hp hn hu (.noFalse6 3 5 6 11 12 13) (by decide)
theorem c58 : (¬ a341 h) → (¬ a400 h) → (¬ a467 h) → (¬ a551 h) → False :=
  sound hp hn hu (.noFalse6 4 5 6 11 12 13) (by decide)
theorem c59 : (¬ a400 h) → (¬ a467 h) → (¬ a551 h) → (¬ a558 h) → False :=
  sound hp hn hu (.noFalse6 5 6 11 12 13 15) (by decide)
theorem c60 : (¬ a400 h) → (¬ a468 h) → (¬ a554 h) → (¬ a560 h) → False :=
  sound hp hn hu (.noFalse6 5 6 11 13 14 15) (by decide)
theorem c61 : (¬ a441 h) → (¬ a477 h) → (¬ a507 h) → (¬ a535 h) → False :=
  sound hp hn hu (.noFalse6 6 7 8 9 12 13) (by decide)
theorem c62 : (a583 h) → (a584 h) → False :=
  sound hp hn hu (.joined35 0 6) (by decide)
theorem c63 : (a51 h) → (¬ a583 h) → False :=
  sound hp hn hu (.end3True 0 5 6) (by decide)
theorem c64 : (¬ a1 h) → (¬ a106 h) → (¬ a199 h) → (¬ a584 h) → False :=
  sound hp hn hu (.end5False 0 1 2 3 6) (by decide)
theorem c65 : (¬ a1 h) → (¬ a107 h) → (¬ a210 h) → (¬ a584 h) → False :=
  sound hp hn hu (.end5False 0 1 2 4 6) (by decide)
theorem c66 : (a585 h) → (a586 h) → False :=
  sound hp hn hu (.joined44 0 7) (by decide)
theorem c67 : (¬ a1 h) → (¬ a110 h) → (¬ a586 h) → False :=
  sound hp hn hu (.end4False 0 1 2 7) (by decide)
theorem c68 : (¬ a3 h) → (¬ a133 h) → (¬ a586 h) → False :=
  sound hp hn hu (.end4False 0 1 4 7) (by decide)
theorem c69 : (¬ a16 h) → (¬ a211 h) → (¬ a586 h) → False :=
  sound hp hn hu (.end4False 0 2 4 7) (by decide)
theorem c70 : (a51 h) → (a396 h) → (¬ a585 h) → False :=
  sound hp hn hu (.end4True 0 5 6 7) (by decide)
theorem c71 : (a589 h) → (a590 h) → False :=
  sound hp hn hu (.joined44 0 8) (by decide)
theorem c72 : (¬ a2 h) → (¬ a123 h) → (¬ a590 h) → False :=
  sound hp hn hu (.end4False 0 1 3 8) (by decide)
theorem c73 : (a16 h) → (a212 h) → (¬ a589 h) → False :=
  sound hp hn hu (.end4True 0 2 4 8) (by decide)
theorem c74 : (a657 h) → (a658 h) → False :=
  sound hp hn hu (.joined44 1 11) (by decide)
theorem c75 : (a659 h) → (a660 h) → False :=
  sound hp hn hu (.joined35 1 11) (by decide)
theorem c76 : (a110 h) → (a242 h) → (¬ a657 h) → False :=
  sound hp hn hu (.end4True 1 2 7 11) (by decide)
theorem c77 : (¬ a124 h) → (¬ a321 h) → (¬ a658 h) → False :=
  sound hp hn hu (.end4False 1 3 9 11) (by decide)
theorem c78 : (¬ a135 h) → (¬ a376 h) → (¬ a658 h) → False :=
  sound hp hn hu (.end4False 1 4 9 11) (by decide)
theorem c79 : (a147 h) → (¬ a659 h) → False :=
  sound hp hn hu (.end3True 1 5 11) (by decide)
theorem c80 : (¬ a161 h) → (¬ a477 h) → (¬ a506 h) → (¬ a660 h) → False :=
  sound hp hn hu (.end5False 1 7 8 9 11) (by decide)
theorem c81 : (a693 h) → (a694 h) → False :=
  sound hp hn hu (.joined44 2 7) (by decide)
theorem c82 : (¬ a197 h) → (¬ a277 h) → (¬ a694 h) → False :=
  sound hp hn hu (.end4False 2 3 4 7) (by decide)
theorem c83 : (a220 h) → (a396 h) → (¬ a693 h) → False :=
  sound hp hn hu (.end4True 2 5 6 7) (by decide)
theorem c84 : (a709 h) → (a710 h) → False :=
  sound hp hn hu (.joined44 2 11) (by decide)
theorem c85 : (a711 h) → (a712 h) → False :=
  sound hp hn hu (.joined35 2 11) (by decide)
theorem c86 : (a199 h) → (a300 h) → (¬ a709 h) → False :=
  sound hp hn hu (.end4True 2 3 6 11) (by decide)
theorem c87 : (a210 h) → (a355 h) → (¬ a709 h) → False :=
  sound hp hn hu (.end4True 2 4 6 11) (by decide)
theorem c88 : (¬ a247 h) → (¬ a506 h) → (¬ a710 h) → False :=
  sound hp hn hu (.end4False 2 8 9 11) (by decide)
theorem c89 : (a225 h) → (¬ a711 h) → False :=
  sound hp hn hu (.end3True 2 5 11) (by decide)
theorem c90 : (¬ a211 h) → (¬ a361 h) → (¬ a485 h) → (¬ a712 h) → False :=
  sound hp hn hu (.end5False 2 4 7 9 11) (by decide)
theorem c91 : (¬ a211 h) → (¬ a362 h) → (¬ a490 h) → (¬ a712 h) → False :=
  sound hp hn hu (.end5False 2 4 7 10 11) (by decide)
theorem c92 : (¬ a212 h) → (¬ a368 h) → (¬ a506 h) → (¬ a712 h) → False :=
  sound hp hn hu (.end5False 2 4 8 9 11) (by decide)
theorem c93 : (¬ a239 h) → (¬ a477 h) → (¬ a506 h) → (¬ a712 h) → False :=
  sound hp hn hu (.end5False 2 7 8 9 11) (by decide)
theorem c94 : (a719 h) → (a720 h) → False :=
  sound hp hn hu (.joined35 2 13) (by decide)
theorem c95 : (a227 h) → (¬ a719 h) → False :=
  sound hp hn hu (.end3True 2 5 13) (by decide)
theorem c96 : (¬ a200 h) → (¬ a308 h) → (¬ a496 h) → (¬ a720 h) → False :=
  sound hp hn hu (.end5False 2 3 7 11 13) (by decide)
theorem c97 : (¬ a211 h) → (¬ a363 h) → (¬ a496 h) → (¬ a720 h) → False :=
  sound hp hn hu (.end5False 2 4 7 11 13) (by decide)
theorem c98 : (¬ a211 h) → (¬ a364 h) → (¬ a499 h) → (¬ a720 h) → False :=
  sound hp hn hu (.end5False 2 4 7 12 13) (by decide)
theorem c99 : (¬ a242 h) → (¬ a495 h) → (¬ a551 h) → (¬ a720 h) → False :=
  sound hp hn hu (.end5False 2 7 11 12 13) (by decide)
theorem c100 : (a757 h) → (a758 h) → False :=
  sound hp hn hu (.joined44 3 11) (by decide)
theorem c101 : (a759 h) → (a760 h) → False :=
  sound hp hn hu (.joined35 3 11) (by decide)
theorem c102 : (a277 h) → (a363 h) → (¬ a757 h) → False :=
  sound hp hn hu (.end4True 3 4 7 11) (by decide)
theorem c103 : (¬ a313 h) → (¬ a506 h) → (¬ a758 h) → False :=
  sound hp hn hu (.end4False 3 8 9 11) (by decide)
theorem c104 : (¬ a320 h) → (¬ a526 h) → (¬ a758 h) → False :=
  sound hp hn hu (.end4False 3 9 10 11) (by decide)
theorem c105 : (a291 h) → (¬ a759 h) → False :=
  sound hp hn hu (.end3True 3 5 11) (by decide)
theorem c106 : (¬ a278 h) → (¬ a368 h) → (¬ a506 h) → (¬ a760 h) → False :=
  sound hp hn hu (.end5False 3 4 8 9 11) (by decide)
theorem c107 : (¬ a278 h) → (¬ a369 h) → (¬ a511 h) → (¬ a760 h) → False :=
  sound hp hn hu (.end5False 3 4 8 10 11) (by decide)
theorem c108 : (¬ a279 h) → (¬ a375 h) → (¬ a526 h) → (¬ a760 h) → False :=
  sound hp hn hu (.end5False 3 4 9 10 11) (by decide)
theorem c109 : (¬ a305 h) → (¬ a477 h) → (¬ a506 h) → (¬ a760 h) → False :=
  sound hp hn hu (.end5False 3 7 8 9 11) (by decide)
theorem c110 : (a761 h) → (a762 h) → False :=
  sound hp hn hu (.joined44 3 12) (by decide)
theorem c111 : (a277 h) → (a364 h) → (¬ a761 h) → False :=
  sound hp hn hu (.end4True 3 4 7 12) (by decide)
theorem c112 : (¬ a279 h) → (¬ a377 h) → (¬ a762 h) → False :=
  sound hp hn hu (.end4False 3 4 9 12) (by decide)
theorem c113 : (a308 h) → (a495 h) → (¬ a761 h) → False :=
  sound hp hn hu (.end4True 3 7 11 12) (by decide)
theorem c114 : (¬ a313 h) → (¬ a507 h) → (¬ a762 h) → False :=
  sound hp hn hu (.end4False 3 8 9 12) (by decide)
theorem c115 : (a767 h) → (a768 h) → False :=
  sound hp hn hu (.joined35 3 13) (by decide)
theorem c116 : (a293 h) → (¬ a767 h) → False :=
  sound hp hn hu (.end3True 3 5 13) (by decide)
theorem c117 : (¬ a300 h) → (¬ a467 h) → (¬ a551 h) → (¬ a768 h) → False :=
  sound hp hn hu (.end5False 3 6 11 12 13) (by decide)
theorem c118 : (a803 h) → (a804 h) → False :=
  sound hp hn hu (.joined35 4 11) (by decide)
theorem c119 : (a346 h) → (¬ a803 h) → False :=
  sound hp hn hu (.end3True 4 5 11) (by decide)
theorem c120 : (¬ a360 h) → (¬ a477 h) → (¬ a506 h) → (¬ a804 h) → False :=
  sound hp hn hu (.end5False 4 7 8 9 11) (by decide)
theorem c121 : (a811 h) → (a812 h) → False :=
  sound hp hn hu (.joined35 4 13) (by decide)
theorem c122 : (a348 h) → (¬ a811 h) → False :=
  sound hp hn hu (.end3True 4 5 13) (by decide)
theorem c123 : (¬ a355 h) → (¬ a467 h) → (¬ a551 h) → (¬ a812 h) → False :=
  sound hp hn hu (.end5False 4 6 11 12 13) (by decide)
theorem c124 : (a843 h) → (a844 h) → False :=
  sound hp hn hu (.joined35 5 11) (by decide)
theorem c125 : (a400 h) → (¬ a843 h) → False :=
  sound hp hn hu (.end3True 5 6 11) (by decide)
theorem c126 : (¬ a405 h) → (¬ a477 h) → (¬ a506 h) → (¬ a844 h) → False :=
  sound hp hn hu (.end5False 5 7 8 9 11) (by decide)
theorem c127 : (a847 h) → (a848 h) → False :=
  sound hp hn hu (.joined35 5 12) (by decide)
theorem c128 : (a431 h) → (¬ a847 h) → False :=
  sound hp hn hu (.end3True 5 11 12) (by decide)
theorem c129 : (¬ a405 h) → (¬ a477 h) → (¬ a507 h) → (¬ a848 h) → False :=
  sound hp hn hu (.end5False 5 7 8 9 12) (by decide)
theorem c130 : (a855 h) → (a856 h) → False :=
  sound hp hn hu (.joined35 5 14) (by decide)
theorem c131 : (a438 h) → (¬ a855 h) → False :=
  sound hp hn hu (.end3True 5 13 14) (by decide)
theorem c132 : (¬ a405 h) → (¬ a478 h) → (¬ a514 h) → (¬ a856 h) → False :=
  sound hp hn hu (.end5False 5 7 8 10 14) (by decide)
theorem c133 : (¬ a406 h) → (¬ a484 h) → (¬ a529 h) → (¬ a856 h) → False :=
  sound hp hn hu (.end5False 5 7 9 10 14) (by decide)
theorem c134 : (a859 h) → (a860 h) → False :=
  sound hp hn hu (.joined35 5 15) (by decide)
theorem c135 : (a439 h) → (¬ a859 h) → False :=
  sound hp hn hu (.end3True 5 13 15) (by decide)
theorem c136 : (¬ a407 h) → (¬ a493 h) → (¬ a550 h) → (¬ a860 h) → False :=
  sound hp hn hu (.end5False 5 7 10 14 15) (by decide)
theorem c137 : (a883 h) → (a884 h) → False :=
  sound hp hn hu (.joined35 6 12) (by decide)
theorem c138 : (a467 h) → (¬ a883 h) → False :=
  sound hp hn hu (.end3True 6 11 12) (by decide)
theorem c139 : (¬ a441 h) → (¬ a477 h) → (¬ a507 h) → (¬ a884 h) → False :=
  sound hp hn hu (.end5False 6 7 8 9 12) (by decide)
theorem c140 : (a913 h) → (a914 h) → False :=
  sound hp hn hu (.joined44 7 12) (by decide)
theorem c141 : (¬ a477 h) → (¬ a507 h) → (¬ a914 h) → False :=
  sound hp hn hu (.end4False 7 8 9 12) (by decide)
theorem c142 : (a485 h) → (a531 h) → (¬ a913 h) → False :=
  sound hp hn hu (.end4True 7 9 11 12) (by decide)
theorem c143 : (a921 h) → (a922 h) → False :=
  sound hp hn hu (.joined44 7 14) (by decide)
theorem c144 : (¬ a478 h) → (¬ a514 h) → (¬ a922 h) → False :=
  sound hp hn hu (.end4False 7 8 10 14) (by decide)
theorem c145 : (¬ a484 h) → (¬ a529 h) → (¬ a922 h) → False :=
  sound hp hn hu (.end4False 7 9 10 14) (by decide)
theorem c146 : (a496 h) → (a554 h) → (¬ a921 h) → False :=
  sound hp hn hu (.end4True 7 11 13 14) (by decide)
theorem c147 : (a925 h) → (a926 h) → False :=
  sound hp hn hu (.joined44 7 15) (by decide)
theorem c148 : (¬ a493 h) → (¬ a550 h) → (¬ a926 h) → False :=
  sound hp hn hu (.end4False 7 10 14 15) (by decide)
theorem c149 : (a499 h) → (a558 h) → (¬ a925 h) → False :=
  sound hp hn hu (.end4True 7 12 13 15) (by decide)
theorem c150 : (a977 h) → (a978 h) → False :=
  sound hp hn hu (.joined44 9 15) (by decide)
theorem c151 : (¬ a529 h) → (¬ a550 h) → (¬ a978 h) → False :=
  sound hp hn hu (.end4False 9 10 14 15) (by decide)
theorem c152 : (a535 h) → (a558 h) → (¬ a977 h) → False :=
  sound hp hn hu (.end4True 9 12 13 15) (by decide)
theorem c153 : (a441 h) → False :=
  sound hp hn hu (.unit 6 7 8 false) (by decide)
theorem c154 : (a477 h) → False :=
  sound hp hn hu (.unit 7 8 9 false) (by decide)
theorem c155 : (¬ a396 h) → False :=
  sound hp hn hu (.unit 5 6 7 true) (by decide)
theorem c156 : (¬ a505 h) → False :=
  sound hp hn hu (.unit 8 9 10 true) (by decide)
theorem c157 : (¬ a557 h) → False :=
  sound hp hn hu (.unit 12 13 14 true) (by decide)
theorem c158 : (¬ a541 h) → False :=
  sound hp hn hu (.unit 10 11 12 true) (by decide)
theorem c159 : (a1 h) → False :=
  sound hp hn hu (.unit 0 1 2 false) (by decide)
theorem c160 : (a405 h) → False :=
  sound hp hn hu (.unit 5 7 8 false) (by decide)
theorem c161 : (a507 h) → False :=
  sound hp hn hu (.unit 8 9 12 false) (by decide)
theorem c162 : (a480 h) → False :=
  fun z0 =>
  have u0 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  have u1 : (¬ a507 h) := fun x => (c161 h hp hn hu) x
  (c9 h hp hn hu) u0 z0 u1
theorem c163 : (¬ a535 h) → False :=
  fun z0 =>
  have u0 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  have u1 : (¬ a507 h) := fun x => (c161 h hp hn hu) x
  have u2 : (¬ a441 h) := fun x => (c153 h hp hn hu) x
  (c61 h hp hn hu) u2 u0 u1 z0
theorem c164 : (¬ a884 h) → False :=
  fun z0 =>
  have u0 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  have u1 : (¬ a507 h) := fun x => (c161 h hp hn hu) x
  have u2 : (¬ a441 h) := fun x => (c153 h hp hn hu) x
  (c139 h hp hn hu) u2 u0 u1 z0
theorem c165 : (a526 h) → False :=
  fun z0 =>
  have u0 : (a505 h) := Classical.byContradiction (fun x => (c156 h hp hn hu) x)
  have u1 : (a541 h) := Classical.byContradiction (fun x => (c158 h hp hn hu) x)
  (c42 h hp hn hu) u0 z0 u1
theorem c166 : (a551 h) → False :=
  fun z0 =>
  have u0 : (a541 h) := Classical.byContradiction (fun x => (c158 h hp hn hu) x)
  have u1 : (a557 h) := Classical.byContradiction (fun x => (c157 h hp hn hu) x)
  (c45 h hp hn hu) u0 z0 u1
theorem c167 : (a406 h) → False :=
  fun z0 =>
  have u0 : (¬ a405 h) := fun x => (c160 h hp hn hu) x
  have u1 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  (c6 h hp hn hu) u0 z0 u1
theorem c168 : (¬ a848 h) → False :=
  fun z0 =>
  have u0 : (¬ a405 h) := fun x => (c160 h hp hn hu) x
  have u1 : (¬ a507 h) := fun x => (c161 h hp hn hu) x
  have u2 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  (c129 h hp hn hu) u0 u2 u1 z0
theorem c169 : (a512 h) → False :=
  fun z0 =>
  have u0 : (¬ a507 h) := fun x => (c161 h hp hn hu) x
  have u1 : (a505 h) := Classical.byContradiction (fun x => (c156 h hp hn hu) x)
  (c12 h hp hn hu) u1 u0 z0
theorem c170 : (¬ a914 h) → False :=
  fun z0 =>
  have u0 : (¬ a507 h) := fun x => (c161 h hp hn hu) x
  have u1 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  (c141 h hp hn hu) u1 u0 z0
theorem c171 : (a491 h) → False :=
  fun z0 =>
  have u0 : (¬ a480 h) := fun x => (c162 h hp hn hu) x
  have u1 : (¬ a512 h) := fun x => (c169 h hp hn hu) x
  (c10 h hp hn hu) u0 z0 u1
theorem c172 : (¬ a531 h) → False :=
  fun z0 =>
  have u0 : (a535 h) := Classical.byContradiction (fun x => (c163 h hp hn hu) x)
  have u1 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c15 h hp hn hu) z0 u0 u1
theorem c173 : (a322 h) → False :=
  fun z0 =>
  have u0 : (a535 h) := Classical.byContradiction (fun x => (c163 h hp hn hu) x)
  have u1 : (a557 h) := Classical.byContradiction (fun x => (c157 h hp hn hu) x)
  (c38 h hp hn hu) z0 u0 u1
theorem c174 : (a377 h) → False :=
  fun z0 =>
  have u0 : (a535 h) := Classical.byContradiction (fun x => (c163 h hp hn hu) x)
  have u1 : (a557 h) := Classical.byContradiction (fun x => (c157 h hp hn hu) x)
  (c41 h hp hn hu) z0 u0 u1
theorem c175 : (a560 h) → False :=
  fun z0 =>
  have u0 : (a535 h) := Classical.byContradiction (fun x => (c163 h hp hn hu) x)
  have u1 : (a557 h) := Classical.byContradiction (fun x => (c157 h hp hn hu) x)
  (c44 h hp hn hu) u0 u1 z0
theorem c176 : (a883 h) → False :=
  fun z0 =>
  have u0 : (a884 h) := Classical.byContradiction (fun x => (c164 h hp hn hu) x)
  (c137 h hp hn hu) z0 u0
theorem c177 : (a847 h) → False :=
  fun z0 =>
  have u0 : (a848 h) := Classical.byContradiction (fun x => (c168 h hp hn hu) x)
  (c127 h hp hn hu) z0 u0
theorem c178 : (a511 h) → False :=
  fun z0 =>
  have u0 : (¬ a512 h) := fun x => (c169 h hp hn hu) x
  have u1 : (a541 h) := Classical.byContradiction (fun x => (c158 h hp hn hu) x)
  (c14 h hp hn hu) z0 u0 u1
theorem c179 : (a913 h) → False :=
  fun z0 =>
  have u0 : (a914 h) := Classical.byContradiction (fun x => (c170 h hp hn hu) x)
  (c140 h hp hn hu) z0 u0
theorem c180 : (a490 h) → False :=
  fun z0 =>
  have u0 : (¬ a491 h) := fun x => (c171 h hp hn hu) x
  have u1 : (a541 h) := Classical.byContradiction (fun x => (c158 h hp hn hu) x)
  (c11 h hp hn hu) z0 u0 u1
theorem c181 : (a485 h) → False :=
  fun z0 =>
  have u0 : (a531 h) := Classical.byContradiction (fun x => (c172 h hp hn hu) x)
  have u1 : (¬ a913 h) := fun x => (c179 h hp hn hu) x
  (c142 h hp hn hu) z0 u0 u1
theorem c182 : (a506 h) → False :=
  fun z0 =>
  have u0 : (a531 h) := Classical.byContradiction (fun x => (c172 h hp hn hu) x)
  have u1 : (¬ a507 h) := fun x => (c161 h hp hn hu) x
  (c13 h hp hn hu) z0 u1 u0
theorem c183 : (a321 h) → False :=
  fun z0 =>
  have u0 : (¬ a322 h) := fun x => (c173 h hp hn hu) x
  have u1 : (a531 h) := Classical.byContradiction (fun x => (c172 h hp hn hu) x)
  (c4 h hp hn hu) z0 u0 u1
theorem c184 : (a376 h) → False :=
  fun z0 =>
  have u0 : (¬ a377 h) := fun x => (c174 h hp hn hu) x
  have u1 : (a531 h) := Classical.byContradiction (fun x => (c172 h hp hn hu) x)
  (c5 h hp hn hu) z0 u0 u1
theorem c185 : (a467 h) → False :=
  fun z0 =>
  have u0 : (¬ a883 h) := fun x => (c176 h hp hn hu) x
  (c138 h hp hn hu) z0 u0
theorem c186 : (a431 h) → False :=
  fun z0 =>
  have u0 : (¬ a847 h) := fun x => (c177 h hp hn hu) x
  (c128 h hp hn hu) z0 u0
theorem c187 : (¬ a844 h) → False :=
  fun z0 =>
  have u0 : (¬ a506 h) := fun x => (c182 h hp hn hu) x
  have u1 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  have u2 : (¬ a405 h) := fun x => (c160 h hp hn hu) x
  (c126 h hp hn hu) u2 u1 u0 z0
theorem c188 : (a468 h) → False :=
  fun z0 =>
  have u0 : (¬ a467 h) := fun x => (c185 h hp hn hu) x
  have u1 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c8 h hp hn hu) u0 z0 u1
theorem c189 : (a843 h) → False :=
  fun z0 =>
  have u0 : (a844 h) := Classical.byContradiction (fun x => (c187 h hp hn hu) x)
  (c124 h hp hn hu) z0 u0
theorem c190 : (a400 h) → False :=
  fun z0 =>
  have u0 : (¬ a843 h) := fun x => (c189 h hp hn hu) x
  (c125 h hp hn hu) z0 u0
theorem c191 : (¬ a51 h) → False :=
  fun z0 =>
  have u0 : (¬ a400 h) := fun x => (c190 h hp hn hu) x
  have u1 : (¬ a467 h) := fun x => (c185 h hp hn hu) x
  have u2 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c54 h hp hn hu) z0 u0 u1 u2
theorem c192 : (¬ a142 h) → False :=
  fun z0 =>
  have u0 : (¬ a400 h) := fun x => (c190 h hp hn hu) x
  have u1 : (¬ a467 h) := fun x => (c185 h hp hn hu) x
  have u2 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c55 h hp hn hu) z0 u0 u1 u2
theorem c193 : (¬ a220 h) → False :=
  fun z0 =>
  have u0 : (¬ a400 h) := fun x => (c190 h hp hn hu) x
  have u1 : (¬ a467 h) := fun x => (c185 h hp hn hu) x
  have u2 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c56 h hp hn hu) z0 u0 u1 u2
theorem c194 : (¬ a286 h) → False :=
  fun z0 =>
  have u0 : (¬ a400 h) := fun x => (c190 h hp hn hu) x
  have u1 : (¬ a467 h) := fun x => (c185 h hp hn hu) x
  have u2 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c57 h hp hn hu) z0 u0 u1 u2
theorem c195 : (¬ a341 h) → False :=
  fun z0 =>
  have u0 : (¬ a400 h) := fun x => (c190 h hp hn hu) x
  have u1 : (¬ a467 h) := fun x => (c185 h hp hn hu) x
  have u2 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c58 h hp hn hu) z0 u0 u1 u2
theorem c196 : (¬ a558 h) → False :=
  fun z0 =>
  have u0 : (¬ a400 h) := fun x => (c190 h hp hn hu) x
  have u1 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  have u2 : (¬ a467 h) := fun x => (c185 h hp hn hu) x
  (c59 h hp hn hu) u0 u2 u1 z0
theorem c197 : (¬ a554 h) → False :=
  fun z0 =>
  have u0 : (¬ a400 h) := fun x => (c190 h hp hn hu) x
  have u1 : (¬ a468 h) := fun x => (c188 h hp hn hu) x
  have u2 : (¬ a560 h) := fun x => (c175 h hp hn hu) x
  (c60 h hp hn hu) u0 u1 z0 u2
theorem c198 : (¬ a583 h) → False :=
  fun z0 =>
  have u0 : (a51 h) := Classical.byContradiction (fun x => (c191 h hp hn hu) x)
  (c63 h hp hn hu) u0 z0
theorem c199 : (¬ a585 h) → False :=
  fun z0 =>
  have u0 : (a51 h) := Classical.byContradiction (fun x => (c191 h hp hn hu) x)
  have u1 : (a396 h) := Classical.byContradiction (fun x => (c155 h hp hn hu) x)
  (c70 h hp hn hu) u0 u1 z0
theorem c200 : (a4 h) → False :=
  fun z0 =>
  have u0 : (a142 h) := Classical.byContradiction (fun x => (c192 h hp hn hu) x)
  have u1 : (a396 h) := Classical.byContradiction (fun x => (c155 h hp hn hu) x)
  (c18 h hp hn hu) z0 u0 u1
theorem c201 : (a17 h) → False :=
  fun z0 =>
  have u0 : (a220 h) := Classical.byContradiction (fun x => (c193 h hp hn hu) x)
  have u1 : (a396 h) := Classical.byContradiction (fun x => (c155 h hp hn hu) x)
  (c19 h hp hn hu) z0 u0 u1
theorem c202 : (a108 h) → False :=
  fun z0 =>
  have u0 : (a220 h) := Classical.byContradiction (fun x => (c193 h hp hn hu) x)
  have u1 : (a396 h) := Classical.byContradiction (fun x => (c155 h hp hn hu) x)
  (c26 h hp hn hu) z0 u0 u1
theorem c203 : (¬ a693 h) → False :=
  fun z0 =>
  have u0 : (a220 h) := Classical.byContradiction (fun x => (c193 h hp hn hu) x)
  have u1 : (a396 h) := Classical.byContradiction (fun x => (c155 h hp hn hu) x)
  (c83 h hp hn hu) u0 u1 z0
theorem c204 : (a29 h) → False :=
  fun z0 =>
  have u0 : (a286 h) := Classical.byContradiction (fun x => (c194 h hp hn hu) x)
  have u1 : (a396 h) := Classical.byContradiction (fun x => (c155 h hp hn hu) x)
  (c20 h hp hn hu) z0 u0 u1
theorem c205 : (a198 h) → False :=
  fun z0 =>
  have u0 : (a286 h) := Classical.byContradiction (fun x => (c194 h hp hn hu) x)
  have u1 : (a396 h) := Classical.byContradiction (fun x => (c155 h hp hn hu) x)
  (c31 h hp hn hu) z0 u0 u1
theorem c206 : (a40 h) → False :=
  fun z0 =>
  have u0 : (a341 h) := Classical.byContradiction (fun x => (c195 h hp hn hu) x)
  have u1 : (a396 h) := Classical.byContradiction (fun x => (c155 h hp hn hu) x)
  (c21 h hp hn hu) z0 u0 u1
theorem c207 : (a209 h) → False :=
  fun z0 =>
  have u0 : (a341 h) := Classical.byContradiction (fun x => (c195 h hp hn hu) x)
  have u1 : (a396 h) := Classical.byContradiction (fun x => (c155 h hp hn hu) x)
  (c32 h hp hn hu) z0 u0 u1
theorem c208 : (¬ a977 h) → False :=
  fun z0 =>
  have u0 : (a558 h) := Classical.byContradiction (fun x => (c196 h hp hn hu) x)
  have u1 : (a535 h) := Classical.byContradiction (fun x => (c163 h hp hn hu) x)
  (c152 h hp hn hu) u1 u0 z0
theorem c209 : (a584 h) → False :=
  fun z0 =>
  have u0 : (a583 h) := Classical.byContradiction (fun x => (c198 h hp hn hu) x)
  (c62 h hp hn hu) u0 z0
theorem c210 : (a586 h) → False :=
  fun z0 =>
  have u0 : (a585 h) := Classical.byContradiction (fun x => (c199 h hp hn hu) x)
  (c66 h hp hn hu) u0 z0
theorem c211 : (¬ a147 h) → False :=
  fun z0 =>
  have u0 : (¬ a4 h) := fun x => (c200 h hp hn hu) x
  have u1 : (¬ a431 h) := fun x => (c186 h hp hn hu) x
  have u2 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c49 h hp hn hu) u0 z0 u1 u2
theorem c212 : (¬ a225 h) → False :=
  fun z0 =>
  have u0 : (¬ a17 h) := fun x => (c201 h hp hn hu) x
  have u1 : (¬ a431 h) := fun x => (c186 h hp hn hu) x
  have u2 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c50 h hp hn hu) u0 z0 u1 u2
theorem c213 : (a694 h) → False :=
  fun z0 =>
  have u0 : (a693 h) := Classical.byContradiction (fun x => (c203 h hp hn hu) x)
  (c81 h hp hn hu) u0 z0
theorem c214 : (¬ a291 h) → False :=
  fun z0 =>
  have u0 : (¬ a29 h) := fun x => (c204 h hp hn hu) x
  have u1 : (¬ a431 h) := fun x => (c186 h hp hn hu) x
  have u2 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c52 h hp hn hu) u0 z0 u1 u2
theorem c215 : (¬ a346 h) → False :=
  fun z0 =>
  have u0 : (¬ a40 h) := fun x => (c206 h hp hn hu) x
  have u1 : (¬ a431 h) := fun x => (c186 h hp hn hu) x
  have u2 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  (c53 h hp hn hu) u0 z0 u1 u2
theorem c216 : (a978 h) → False :=
  fun z0 =>
  have u0 : (a977 h) := Classical.byContradiction (fun x => (c208 h hp hn hu) x)
  (c150 h hp hn hu) u0 z0
theorem c217 : (¬ a110 h) → False :=
  fun z0 =>
  have u0 : (¬ a586 h) := fun x => (c210 h hp hn hu) x
  have u1 : (¬ a1 h) := fun x => (c159 h hp hn hu) x
  (c67 h hp hn hu) u1 z0 u0
theorem c218 : (¬ a659 h) → False :=
  fun z0 =>
  have u0 : (a147 h) := Classical.byContradiction (fun x => (c211 h hp hn hu) x)
  (c79 h hp hn hu) u0 z0
theorem c219 : (¬ a711 h) → False :=
  fun z0 =>
  have u0 : (a225 h) := Classical.byContradiction (fun x => (c212 h hp hn hu) x)
  (c89 h hp hn hu) u0 z0
theorem c220 : (¬ a759 h) → False :=
  fun z0 =>
  have u0 : (a291 h) := Classical.byContradiction (fun x => (c214 h hp hn hu) x)
  (c105 h hp hn hu) u0 z0
theorem c221 : (¬ a803 h) → False :=
  fun z0 =>
  have u0 : (a346 h) := Classical.byContradiction (fun x => (c215 h hp hn hu) x)
  (c119 h hp hn hu) u0 z0
theorem c222 : (a660 h) → False :=
  fun z0 =>
  have u0 : (a659 h) := Classical.byContradiction (fun x => (c218 h hp hn hu) x)
  (c75 h hp hn hu) u0 z0
theorem c223 : (a712 h) → False :=
  fun z0 =>
  have u0 : (a711 h) := Classical.byContradiction (fun x => (c219 h hp hn hu) x)
  (c85 h hp hn hu) u0 z0
theorem c224 : (a760 h) → False :=
  fun z0 =>
  have u0 : (a759 h) := Classical.byContradiction (fun x => (c220 h hp hn hu) x)
  (c101 h hp hn hu) u0 z0
theorem c225 : (a804 h) → False :=
  fun z0 =>
  have u0 : (a803 h) := Classical.byContradiction (fun x => (c221 h hp hn hu) x)
  (c118 h hp hn hu) u0 z0
theorem c226 : (¬ a161 h) → False :=
  fun z0 =>
  have u0 : (¬ a660 h) := fun x => (c222 h hp hn hu) x
  have u1 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  have u2 : (¬ a506 h) := fun x => (c182 h hp hn hu) x
  (c80 h hp hn hu) z0 u1 u2 u0
theorem c227 : (¬ a239 h) → False :=
  fun z0 =>
  have u0 : (¬ a712 h) := fun x => (c223 h hp hn hu) x
  have u1 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  have u2 : (¬ a506 h) := fun x => (c182 h hp hn hu) x
  (c93 h hp hn hu) z0 u1 u2 u0
theorem c228 : (¬ a305 h) → False :=
  fun z0 =>
  have u0 : (¬ a760 h) := fun x => (c224 h hp hn hu) x
  have u1 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  have u2 : (¬ a506 h) := fun x => (c182 h hp hn hu) x
  (c109 h hp hn hu) z0 u1 u2 u0
theorem c229 : (¬ a360 h) → False :=
  fun z0 =>
  have u0 : (¬ a804 h) := fun x => (c225 h hp hn hu) x
  have u1 : (¬ a477 h) := fun x => (c154 h hp hn hu) x
  have u2 : (¬ a506 h) := fun x => (c182 h hp hn hu) x
  (c120 h hp hn hu) z0 u1 u2 u0
theorem c230 : (¬ a111 h) → False :=
  fun z0 =>
  have u0 : (a161 h) := Classical.byContradiction (fun x => (c226 h hp hn hu) x)
  have u1 : (a110 h) := Classical.byContradiction (fun x => (c217 h hp hn hu) x)
  (c1 h hp hn hu) u1 z0 u0
theorem c231 : (a478 h) → False :=
  fun z0 =>
  have u0 : (a239 h) := Classical.byContradiction (fun x => (c227 h hp hn hu) x)
  have u1 : (a110 h) := Classical.byContradiction (fun x => (c217 h hp hn hu) x)
  (c27 h hp hn hu) u1 u0 z0
theorem c232 : (a247 h) → False :=
  fun z0 =>
  have u0 : (a111 h) := Classical.byContradiction (fun x => (c230 h hp hn hu) x)
  have u1 : (a505 h) := Classical.byContradiction (fun x => (c156 h hp hn hu) x)
  (c28 h hp hn hu) u0 z0 u1
theorem c233 : (a407 h) → False :=
  fun z0 =>
  have u0 : (¬ a478 h) := fun x => (c231 h hp hn hu) x
  have u1 : (¬ a405 h) := fun x => (c160 h hp hn hu) x
  (c7 h hp hn hu) u1 z0 u0
theorem c234 : (¬ a710 h) → False :=
  fun z0 =>
  have u0 : (¬ a247 h) := fun x => (c232 h hp hn hu) x
  have u1 : (¬ a506 h) := fun x => (c182 h hp hn hu) x
  (c88 h hp hn hu) u0 u1 z0
theorem c235 : (a709 h) → False :=
  fun z0 =>
  have u0 : (a710 h) := Classical.byContradiction (fun x => (c234 h hp hn hu) x)
  (c84 h hp hn hu) z0 u0
theorem c236 : (¬ a278 h) → (a514 h) → False :=
  fun z0 z1 =>
  have u0 : (¬ a506 h) := fun x => (c182 h hp hn hu) x
  have u1 : (¬ a760 h) := fun x => (c224 h hp hn hu) x
  have u2 : (¬ a511 h) := fun x => (c178 h hp hn hu) x
  have u3 : (a505 h) := Classical.byContradiction (fun x => (c156 h hp hn hu) x)
  have u4 : (¬ a978 h) := fun x => (c216 h hp hn hu) x
  have u5 : (a368 h) := Classical.byContradiction (fun x => (c106 h hp hn hu) z0 x u0 u1)
  have u6 : (a369 h) := Classical.byContradiction (fun x => (c107 h hp hn hu) z0 x u2 u1)
  have u7 : (¬ a529 h) := fun x => (c39 h hp hn hu) u5 u3 x
  have u8 : (¬ a550 h) := fun x => (c40 h hp hn hu) u6 z1 x
  (c151 h hp hn hu) u7 u8 u4
theorem c237 : (¬ a211 h) → (¬ a550 h) → (a277 h) → False :=
  fun z0 z1 z2 =>
  have u0 : (¬ a978 h) := fun x => (c216 h hp hn hu) x
  have u1 : (a505 h) := Classical.byContradiction (fun x => (c156 h hp hn hu) x)
  have u2 : (¬ a507 h) := fun x => (c161 h hp hn hu) x
  have u3 : (¬ a712 h) := fun x => (c223 h hp hn hu) x
  have u4 : (¬ a490 h) := fun x => (c180 h hp hn hu) x
  have u5 : (¬ a407 h) := fun x => (c233 h hp hn hu) x
  have u6 : (a558 h) := Classical.byContradiction (fun x => (c196 h hp hn hu) x)
  have u7 : (¬ a108 h) := fun x => (c202 h hp hn hu) x
  have u8 : (¬ a1 h) := fun x => (c159 h hp hn hu) x
  have u9 : (a529 h) := Classical.byContradiction (fun x => (c151 h hp hn hu) x z1 u0)
  have u10 : (¬ a313 h) := fun x => (c37 h hp hn hu) x u1 u9
  have u11 : (a762 h) := Classical.byContradiction (fun x => (c114 h hp hn hu) u10 u2 x)
  have u12 : (¬ a761 h) := fun x => (c110 h hp hn hu) x u11
  have u13 : (¬ a364 h) := fun x => (c111 h hp hn hu) z2 x u12
  have u14 : (a362 h) := Classical.byContradiction (fun x => (c91 h hp hn hu) z0 x u4 u3)
  have u15 : (¬ a493 h) := fun x => (c34 h hp hn hu) z2 u14 x
  have u16 : (a926 h) := Classical.byContradiction (fun x => (c148 h hp hn hu) u15 z1 x)
  have u17 : (a860 h) := Classical.byContradiction (fun x => (c136 h hp hn hu) u5 u15 z1 x)
  have u18 : (¬ a925 h) := fun x => (c147 h hp hn hu) x u16
  have u19 : (¬ a859 h) := fun x => (c134 h hp hn hu) x u17
  have u20 : (¬ a499 h) := fun x => (c149 h hp hn hu) x u6 u18
  have u21 : (¬ a439 h) := fun x => (c135 h hp hn hu) x u19
  have u22 : (a720 h) := Classical.byContradiction (fun x => (c98 h hp hn hu) z0 u13 u20 x)
  have u23 : (a227 h) := Classical.byContradiction (fun x => (c48 h hp hn hu) u8 u7 x u21)
  have u24 : (¬ a719 h) := fun x => (c94 h hp hn hu) x u22
  (c95 h hp hn hu) u23 u24
theorem c238 : (¬ a107 h) → False :=
  fun z0 =>
  have u0 : (¬ a209 h) := fun x => (c207 h hp hn hu) x
  have u1 : (¬ a584 h) := fun x => (c209 h hp hn hu) x
  have u2 : (¬ a1 h) := fun x => (c159 h hp hn hu) x
  have u3 : (¬ a709 h) := fun x => (c235 h hp hn hu) x
  have u4 : (¬ a467 h) := fun x => (c185 h hp hn hu) x
  have u5 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  have u6 : (a348 h) := Classical.byContradiction (fun x => (c47 h hp hn hu) u2 z0 u0 x)
  have u7 : (a210 h) := Classical.byContradiction (fun x => (c65 h hp hn hu) u2 z0 x u1)
  have u8 : (a811 h) := Classical.byContradiction (fun x => (c122 h hp hn hu) u6 x)
  have u9 : (¬ a355 h) := fun x => (c87 h hp hn hu) u7 x u3
  have u10 : (¬ a812 h) := fun x => (c121 h hp hn hu) u8 x
  (c123 h hp hn hu) u9 u4 u5 u10
theorem c239 : (a211 h) → False :=
  fun z0 =>
  have u0 : (a107 h) := Classical.byContradiction (fun x => (c238 h hp hn hu) x)
  have u1 : (a360 h) := Classical.byContradiction (fun x => (c229 h hp hn hu) x)
  (c25 h hp hn hu) u0 z0 u1
theorem c240 : (¬ a16 h) → False :=
  fun z0 =>
  have u0 : (¬ a211 h) := fun x => (c239 h hp hn hu) x
  have u1 : (¬ a586 h) := fun x => (c210 h hp hn hu) x
  (c69 h hp hn hu) z0 u0 u1
theorem c241 : (¬ a361 h) → False :=
  fun z0 =>
  have u0 : (¬ a211 h) := fun x => (c239 h hp hn hu) x
  have u1 : (¬ a485 h) := fun x => (c181 h hp hn hu) x
  have u2 : (¬ a712 h) := fun x => (c223 h hp hn hu) x
  (c90 h hp hn hu) u0 z0 u1 u2
theorem c242 : (a277 h) → False :=
  fun z0 =>
  have u0 : (a305 h) := Classical.byContradiction (fun x => (c228 h hp hn hu) x)
  have u1 : (¬ a712 h) := fun x => (c223 h hp hn hu) x
  have u2 : (a16 h) := Classical.byContradiction (fun x => (c240 h hp hn hu) x)
  have u3 : (a361 h) := Classical.byContradiction (fun x => (c241 h hp hn hu) x)
  have u4 : (¬ a406 h) := fun x => (c167 h hp hn hu) x
  have u5 : (a554 h) := Classical.byContradiction (fun x => (c197 h hp hn hu) x)
  have u6 : (¬ a560 h) := fun x => (c175 h hp hn hu) x
  have u7 : (¬ a17 h) := fun x => (c201 h hp hn hu) x
  have u8 : (¬ a211 h) := fun x => (c239 h hp hn hu) x
  have u9 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  have u10 : (a110 h) := Classical.byContradiction (fun x => (c217 h hp hn hu) x)
  have u11 : (¬ a526 h) := fun x => (c165 h hp hn hu) x
  have u12 : (¬ a506 h) := fun x => (c182 h hp hn hu) x
  have u13 : (a505 h) := Classical.byContradiction (fun x => (c156 h hp hn hu) x)
  have u14 : (¬ a321 h) := fun x => (c183 h hp hn hu) x
  have u15 : (a278 h) := Classical.byContradiction (fun x => (c3 h hp hn hu) z0 x u0)
  have u16 : (¬ a368 h) := fun x => (c36 h hp hn hu) u15 x u13
  have u17 : (a212 h) := Classical.byContradiction (fun x => (c92 h hp hn hu) x u16 u12 u1)
  have u18 : (a550 h) := Classical.byContradiction (fun x => (c237 h hp hn hu) u8 x z0)
  have u19 : (a589 h) := Classical.byContradiction (fun x => (c73 h hp hn hu) u2 u17 x)
  have u20 : (¬ a484 h) := fun x => (c33 h hp hn hu) z0 u3 x
  have u21 : (¬ a529 h) := fun x => (c43 h hp hn hu) u13 x u18
  have u22 : (¬ a590 h) := fun x => (c71 h hp hn hu) u19 x
  have u23 : (a856 h) := Classical.byContradiction (fun x => (c133 h hp hn hu) u4 u20 u21 x)
  have u24 : (a922 h) := Classical.byContradiction (fun x => (c145 h hp hn hu) u20 u21 x)
  have u25 : (¬ a855 h) := fun x => (c130 h hp hn hu) x u23
  have u26 : (¬ a921 h) := fun x => (c143 h hp hn hu) x u24
  have u27 : (¬ a438 h) := fun x => (c131 h hp hn hu) x u25
  have u28 : (¬ a496 h) := fun x => (c146 h hp hn hu) x u5 u26
  have u29 : (a227 h) := Classical.byContradiction (fun x => (c51 h hp hn hu) u7 x u27 u6)
  have u30 : (a719 h) := Classical.byContradiction (fun x => (c95 h hp hn hu) u29 x)
  have u31 : (¬ a720 h) := fun x => (c94 h hp hn hu) u30 x
  have u32 : (a363 h) := Classical.byContradiction (fun x => (c97 h hp hn hu) u8 x u28 u31)
  have u33 : (¬ a495 h) := fun x => (c35 h hp hn hu) z0 u32 x
  have u34 : (a757 h) := Classical.byContradiction (fun x => (c102 h hp hn hu) z0 u32 x)
  have u35 : (a242 h) := Classical.byContradiction (fun x => (c99 h hp hn hu) x u33 u9 u31)
  have u36 : (¬ a758 h) := fun x => (c100 h hp hn hu) u34 x
  have u37 : (a657 h) := Classical.byContradiction (fun x => (c76 h hp hn hu) u10 u35 x)
  have u38 : (a320 h) := Classical.byContradiction (fun x => (c104 h hp hn hu) x u11 u36)
  have u39 : (a313 h) := Classical.byContradiction (fun x => (c103 h hp hn hu) x u12 u36)
  have u40 : (¬ a658 h) := fun x => (c74 h hp hn hu) u37 x
  have u41 : (¬ a123 h) := fun x => (c29 h hp hn hu) x u39 u13
  have u42 : (a124 h) := Classical.byContradiction (fun x => (c77 h hp hn hu) x u14 u40)
  have u43 : (a2 h) := Classical.byContradiction (fun x => (c72 h hp hn hu) x u41 u22)
  (c16 h hp hn hu) u43 u42 u38
theorem c243 : (¬ a197 h) → False :=
  fun z0 =>
  have u0 : (¬ a277 h) := fun x => (c242 h hp hn hu) x
  have u1 : (¬ a694 h) := fun x => (c213 h hp hn hu) x
  (c82 h hp hn hu) z0 u0 u1
theorem c244 : (a106 h) → (¬ a720 h) → False :=
  fun z0 z1 =>
  have u0 : (a305 h) := Classical.byContradiction (fun x => (c228 h hp hn hu) x)
  have u1 : (a197 h) := Classical.byContradiction (fun x => (c243 h hp hn hu) x)
  have u2 : (¬ a506 h) := fun x => (c182 h hp hn hu) x
  have u3 : (¬ a760 h) := fun x => (c224 h hp hn hu) x
  have u4 : (¬ a526 h) := fun x => (c165 h hp hn hu) x
  have u5 : (¬ a377 h) := fun x => (c174 h hp hn hu) x
  have u6 : (a505 h) := Classical.byContradiction (fun x => (c156 h hp hn hu) x)
  have u7 : (¬ a478 h) := fun x => (c231 h hp hn hu) x
  have u8 : (a161 h) := Classical.byContradiction (fun x => (c226 h hp hn hu) x)
  have u9 : (¬ a586 h) := fun x => (c210 h hp hn hu) x
  have u10 : (a554 h) := Classical.byContradiction (fun x => (c197 h hp hn hu) x)
  have u11 : (¬ a376 h) := fun x => (c184 h hp hn hu) x
  have u12 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  have u13 : (a110 h) := Classical.byContradiction (fun x => (c217 h hp hn hu) x)
  have u14 : (¬ a200 h) := fun x => (c24 h hp hn hu) z0 x u0
  have u15 : (¬ a278 h) := fun x => (c22 h hp hn hu) z0 u1 x
  have u16 : (¬ a279 h) := fun x => (c23 h hp hn hu) z0 u1 x
  have u17 : (a368 h) := Classical.byContradiction (fun x => (c106 h hp hn hu) u15 x u2 u3)
  have u18 : (¬ a514 h) := fun x => (c236 h hp hn hu) u15 x
  have u19 : (a375 h) := Classical.byContradiction (fun x => (c108 h hp hn hu) u16 x u4 u3)
  have u20 : (a762 h) := Classical.byContradiction (fun x => (c112 h hp hn hu) u16 u5 x)
  have u21 : (¬ a134 h) := fun x => (c30 h hp hn hu) x u17 u6
  have u22 : (a922 h) := Classical.byContradiction (fun x => (c144 h hp hn hu) u7 u18 x)
  have u23 : (¬ a761 h) := fun x => (c110 h hp hn hu) x u20
  have u24 : (¬ a133 h) := fun x => (c2 h hp hn hu) x u21 u8
  have u25 : (¬ a921 h) := fun x => (c143 h hp hn hu) x u22
  have u26 : (a3 h) := Classical.byContradiction (fun x => (c68 h hp hn hu) x u24 u9)
  have u27 : (¬ a496 h) := fun x => (c146 h hp hn hu) x u10 u25
  have u28 : (¬ a135 h) := fun x => (c17 h hp hn hu) u26 x u19
  have u29 : (a308 h) := Classical.byContradiction (fun x => (c96 h hp hn hu) u14 x u27 z1)
  have u30 : (a658 h) := Classical.byContradiction (fun x => (c78 h hp hn hu) u28 u11 x)
  have u31 : (¬ a495 h) := fun x => (c113 h hp hn hu) u29 x u23
  have u32 : (¬ a657 h) := fun x => (c74 h hp hn hu) x u30
  have u33 : (a242 h) := Classical.byContradiction (fun x => (c99 h hp hn hu) x u31 u12 z1)
  (c76 h hp hn hu) u13 u33 u32
theorem c245 : (¬ a106 h) → False :=
  fun z0 =>
  have u0 : (¬ a198 h) := fun x => (c205 h hp hn hu) x
  have u1 : (¬ a584 h) := fun x => (c209 h hp hn hu) x
  have u2 : (¬ a1 h) := fun x => (c159 h hp hn hu) x
  have u3 : (¬ a709 h) := fun x => (c235 h hp hn hu) x
  have u4 : (¬ a467 h) := fun x => (c185 h hp hn hu) x
  have u5 : (¬ a551 h) := fun x => (c166 h hp hn hu) x
  have u6 : (a293 h) := Classical.byContradiction (fun x => (c46 h hp hn hu) u2 z0 u0 x)
  have u7 : (a199 h) := Classical.byContradiction (fun x => (c64 h hp hn hu) u2 z0 x u1)
  have u8 : (a767 h) := Classical.byContradiction (fun x => (c116 h hp hn hu) u6 x)
  have u9 : (¬ a300 h) := fun x => (c86 h hp hn hu) u7 x u3
  have u10 : (¬ a768 h) := fun x => (c115 h hp hn hu) u8 x
  (c117 h hp hn hu) u9 u4 u5 u10
theorem c246 : (a278 h) → False :=
  fun z0 =>
  have u0 : (a106 h) := Classical.byContradiction (fun x => (c245 h hp hn hu) x)
  have u1 : (a197 h) := Classical.byContradiction (fun x => (c243 h hp hn hu) x)
  (c22 h hp hn hu) u0 u1 z0
theorem c247 : (¬ a720 h) → False :=
  fun z0 =>
  have u0 : (a106 h) := Classical.byContradiction (fun x => (c245 h hp hn hu) x)
  (c244 h hp hn hu) u0 z0
theorem c248 : (a514 h) → False :=
  fun z0 =>
  have u0 : (¬ a278 h) := fun x => (c246 h hp hn hu) x
  (c236 h hp hn hu) u0 z0
theorem c249 : (a719 h) → False :=
  fun z0 =>
  have u0 : (a720 h) := Classical.byContradiction (fun x => (c247 h hp hn hu) x)
  (c94 h hp hn hu) z0 u0
theorem c250 : (¬ a856 h) → False :=
  fun z0 =>
  have u0 : (¬ a514 h) := fun x => (c248 h hp hn hu) x
  have u1 : (¬ a405 h) := fun x => (c160 h hp hn hu) x
  have u2 : (¬ a478 h) := fun x => (c231 h hp hn hu) x
  (c132 h hp hn hu) u1 u2 u0 z0
theorem c251 : (a227 h) → False :=
  fun z0 =>
  have u0 : (¬ a719 h) := fun x => (c249 h hp hn hu) x
  (c95 h hp hn hu) z0 u0
theorem c252 : (a855 h) → False :=
  fun z0 =>
  have u0 : (a856 h) := Classical.byContradiction (fun x => (c250 h hp hn hu) x)
  (c130 h hp hn hu) z0 u0
theorem c253 : (¬ a438 h) → False :=
  fun z0 =>
  have u0 : (¬ a227 h) := fun x => (c251 h hp hn hu) x
  have u1 : (¬ a17 h) := fun x => (c201 h hp hn hu) x
  have u2 : (¬ a560 h) := fun x => (c175 h hp hn hu) x
  (c51 h hp hn hu) u1 u0 z0 u2
theorem c254 : False :=
  have u0 : (a438 h) := Classical.byContradiction (fun x => (c253 h hp hn hu) x)
  have u1 : (¬ a855 h) := fun x => (c252 h hp hn hu) x
  (c131 h hp hn hu) u0 u1
end
end Proof_n00039
theorem n00039 (h : Coloring) (hp : Packet h)
    (h67 : h 6 7 8 = false)
    (h78 : h 7 8 9 = false)
    (hl : h 5 6 7 = true)
    (hr : h 8 9 10 = true)
    (s0 : h 12 13 14 = true)
    (s1 : h 10 11 12 = true)
    (s2 : h 0 1 2 = false)
    (s3 : h 5 7 8 = false)
    (s4 : h 8 9 12 = false)
    : Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply Proof_n00039.c254 h hp hn
  intro u hu
  simp only [Proof_n00039.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h67
  · exact h78
  · exact hl
  · exact hr
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
#print axioms n00039
end W40LeafSemantic
