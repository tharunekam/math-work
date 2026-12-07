import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067488 (j : Fin 96) (h : (67488+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67488+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 809869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 404959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67498 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 810013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67504 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 540041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67506 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 270029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67510 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2430397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67512 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2430469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67516 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 38889793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67518 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7292053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67522 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2430829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67524 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1215451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67530 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3241489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 405211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67536 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2431333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 405247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67542 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 810517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67546 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 540377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67548 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1621177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67552 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2161697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67554 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3647971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67560 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3242929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 270269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 810853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 405439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67576 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1216387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 810949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 405499)⟩
end Erdos203Work.SmallBound
