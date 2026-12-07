import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0005376 (j : Fin 96) (h : (5376+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(5376+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 5376 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 96787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5380 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 43049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5400 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 1036993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5404 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 194581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5418 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 65029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5422 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5436 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 86993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5442 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5446 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 43577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5448 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 294247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5458 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 294787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5460 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 98299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5464 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 43721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5470 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 98479)⟩
end Erdos203Work.SmallBound
