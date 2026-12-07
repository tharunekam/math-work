import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0068448 (j : Fin 96) (h : (68448+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(68448+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 68448 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 273797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68452 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6571489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 273821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68458 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3696787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68460 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1232299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68464 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 19717921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68466 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 19718497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68470 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68472 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 821677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68476 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 547817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68478 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1643497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 410899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68484 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 273941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68490 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 52601089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68494 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 410983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68502 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 822037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68506 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2466253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68508 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1644217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68512 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2192417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 274061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68518 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 548153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 411127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68524 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 548201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68526 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2466973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68530 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6578977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68532 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 33307039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68536 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3289777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68538 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 22206637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137087)⟩
end Erdos203Work.SmallBound
