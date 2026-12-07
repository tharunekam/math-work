import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074400 (j : Fin 96) (h : (74400+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74400+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74400 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1190417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74404 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 892861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 297629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 892933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74412 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1785913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 446503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74418 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 893029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74422 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4018843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74424 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1786201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74430 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1190897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74434 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 595481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74436 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1786489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 446647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74442 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 893317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74446 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 595577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74448 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 297797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74452 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4020463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 446731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 893509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 446767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74464 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1340407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 446827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74472 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 297893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 446863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74478 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4021867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74482 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 893797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 446911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1340803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74490 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 12067543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74494 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 148991)⟩
end Erdos203Work.SmallBound
