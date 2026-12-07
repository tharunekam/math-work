import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086400 (j : Fin 96) (h : (86400+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86400+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86400 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4147249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 518431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86406 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1555327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 518467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1036957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86416 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 691337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86418 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2074057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86422 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6222457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 345701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 518587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 345749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86442 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 345773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86446 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3112093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86448 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1556083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86452 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1037437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86454 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3112381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86458 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1556263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 518767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86464 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 691721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86466 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 345869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1037653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86472 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1037677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 518863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86478 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1556623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86482 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3113389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 518911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86488 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4151473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86490 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1037893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86494 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1037941)⟩
end Erdos203Work.SmallBound
