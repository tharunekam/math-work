import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0014400 (j : Fin 96) (h : (14400+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(14400+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 14400 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 259219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14404 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 777871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14406 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 345769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14412 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14416 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 115337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14418 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 2768449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14424 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 346201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14436 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 259867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14440 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 173293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14442 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14446 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 260047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14448 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 2080657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14454 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 260191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14458 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 260263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 86767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14464 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 347161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14466 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 347209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14470 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 115769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14472 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 926273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14476 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 260587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14478 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 57917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14482 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 463457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14484 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 695281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14490 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 4173409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14494 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1391521)⟩
end Erdos203Work.SmallBound
