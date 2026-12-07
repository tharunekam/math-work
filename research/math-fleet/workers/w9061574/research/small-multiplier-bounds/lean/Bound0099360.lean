import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0099360 (j : Fin 96) (h : (99360+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(99360+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 99360 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10730989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99364 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 794921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99376 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3577573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99382 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3180257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99384 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99388 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1789003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99390 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 42936913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99394 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 795161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99400 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1789219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99406 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5367979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99408 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1192909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99412 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99414 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2385961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99418 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99420 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3579157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99426 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1789687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99442 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3579949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 596707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99454 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2386921)⟩
end Erdos203Work.SmallBound
