import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0022368 (j : Fin 96) (h : (22368+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(22368+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 22368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22372 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 536953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22374 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22378 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 179033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 134287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22386 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 805933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22390 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 268693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 134359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22396 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 6450337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22402 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 537673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22404 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 268861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22410 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1075729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22414 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 179321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22422 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 358769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22426 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 403687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22428 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 538297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22434 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 269221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22438 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22440 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 4308673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22444 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 269341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 134683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 134707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22452 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 808309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22456 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 179657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22458 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1212787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44927)⟩
end Erdos203Work.SmallBound
