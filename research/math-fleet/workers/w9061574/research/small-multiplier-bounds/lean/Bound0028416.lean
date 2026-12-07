import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028416 (j : Fin 96) (h : (28416+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28416+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 170503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 170539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28426 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3070117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28432 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2729569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28434 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 511831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 341269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 170647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28446 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 512047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 170707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28452 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 6145849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28456 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1536679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 341557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28464 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 5465281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 341629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 170827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28476 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28482 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28486 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 512767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 683833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 170971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28498 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 171007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28504 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 342061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 171043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28510 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1368529)⟩
end Erdos203Work.SmallBound
