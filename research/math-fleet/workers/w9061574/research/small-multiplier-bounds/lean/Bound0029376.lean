import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0029376 (j : Fin 96) (h : (29376+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(29376+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 29376 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1880129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29380 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 176299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29386 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 528967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29388 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 529003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29394 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 352741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29398 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 529183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 352813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 176431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29406 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 470513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 176467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29412 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 470609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 176503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29418 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2118169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29422 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 941537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 353149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29430 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 353173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 176611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29436 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 470993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29440 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 353293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29442 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29446 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 235577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29448 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29454 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 471281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29458 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 235673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29460 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1060597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 176791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29466 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3182437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29470 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58943)⟩
end Erdos203Work.SmallBound
