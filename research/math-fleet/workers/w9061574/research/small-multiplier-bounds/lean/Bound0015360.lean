import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0015360 (j : Fin 96) (h : (15360+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15360+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 15360 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 184333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15364 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 122921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 61469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 61493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15376 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 123017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15378 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 276823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15382 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 492257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15388 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 123113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15394 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 492641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15400 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 61613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15406 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1479073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 61637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15414 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 246641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15418 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15420 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 277579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15426 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 246833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15430 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 123449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15432 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 246929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 61757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15442 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 833923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 61781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15448 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 123593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 92707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15454 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30911)⟩
end Erdos203Work.SmallBound
