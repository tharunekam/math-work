import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0080448 (j : Fin 96) (h : (80448+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(80448+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 80448 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5792329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 321821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80458 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8689573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80464 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1448371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80472 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 965677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80478 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 965749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80482 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80484 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1287761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1448803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80496 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1448947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80500 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 644009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80502 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80506 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 644057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80508 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80512 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 966157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80514 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1449271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80518 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 483127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80524 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 644201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80526 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80530 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 966373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80532 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4348783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80536 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 644297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80538 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5154497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161087)⟩
end Erdos203Work.SmallBound
