import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0041472 (j : Fin 96) (h : (41472+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(41472+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 41472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41476 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2239759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41478 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 11945953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41482 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 995593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41484 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 165941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 497869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41490 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 663857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41496 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2240839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41502 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 166013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41506 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 996169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41508 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1992433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 249079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41514 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 498181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41518 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 747343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 249127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41524 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 332201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41526 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 996649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 83063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 249199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41536 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4485997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 166157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41542 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3988129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41544 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 747811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41548 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 332393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 498613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41554 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 332441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41556 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 997369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 249367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41562 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5985073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 748207)⟩
end Erdos203Work.SmallBound
