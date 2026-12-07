import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0008448 (j : Fin 96) (h : (8448+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(8448+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 8448 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8452 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1217233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8454 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 135281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8458 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 203017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 50767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8464 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 152407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8470 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8472 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8476 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 203449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8478 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 101749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8482 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 101797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8484 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8490 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 152839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 50971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8496 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 152947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 102013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8502 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 612217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 51043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8508 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 408433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 102229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8520 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 102253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 51151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8526 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 153487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8530 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 818977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 51199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8536 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 409777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 34157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8542 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 205033)⟩
end Erdos203Work.SmallBound
