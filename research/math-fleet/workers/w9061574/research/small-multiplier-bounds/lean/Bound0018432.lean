import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0018432 (j : Fin 96) (h : (18432+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18432+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 18432 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 221197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18444 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 332011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 221413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18456 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 295313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18462 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 664669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18466 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 997219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 36947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18474 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 295601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18478 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 332623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 221773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18484 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 147881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 110947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18492 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 73973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18496 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 147977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18498 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 221989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18502 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 666109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18510 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1777057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 111091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 111103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 111127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 74093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18526 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 444649)⟩
end Erdos203Work.SmallBound
