import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0051456 (j : Fin 96) (h : (51456+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(51456+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 51456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 926227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51460 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1852597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51462 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 19761793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51466 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 411737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51468 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2779327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51472 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 617677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 308851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51478 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 411833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 308887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51484 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1853461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 205949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51490 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51492 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 617917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51496 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1235929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51498 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 926983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51502 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 206021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51508 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 412073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51510 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 11126377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 309091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 206069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51522 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1236553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51526 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7419889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 618349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51532 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51534 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 618421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51540 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 25048927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51544 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51546 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 824753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51550 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4948897)⟩
end Erdos203Work.SmallBound
