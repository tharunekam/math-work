import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004416 (j : Fin 96) (h : (4416+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4416+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4420 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 79579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 26539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4426 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 79687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 53149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4434 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 106441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 53269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 26647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4444 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 106681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4450 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 142433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4452 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 53437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4456 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 160453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4462 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 160669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4464 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 857281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4468 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 35753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 53653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4476 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4482 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 242083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4486 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 35897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 26959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4498 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 54013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 9011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 27067)⟩
end Erdos203Work.SmallBound
