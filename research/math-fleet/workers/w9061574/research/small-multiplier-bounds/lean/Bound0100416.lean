import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100416 (j : Fin 96) (h : (100416+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100416+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100422 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2410153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100426 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 803417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100428 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1807723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100434 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10846981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100438 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 803513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 602647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100446 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2410729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 602743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100458 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7233049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100464 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1205629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1205653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100474 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3617101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100476 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 602887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100482 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2411593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100486 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 803897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100492 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100498 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5426947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1206013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100506 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 402029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100510 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3618397)⟩
end Erdos203Work.SmallBound
