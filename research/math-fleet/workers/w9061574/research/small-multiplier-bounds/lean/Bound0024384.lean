import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024384 (j : Fin 96) (h : (24384+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24384+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24384 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 390161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24394 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 195161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 97613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24406 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 5271913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24408 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 292909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24412 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 585913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24414 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 439471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24418 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 195353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24424 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 195401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24430 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 293173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24432 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 3518353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24436 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 195497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 293269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24442 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 586633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24444 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 880021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24448 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 195593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 293413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24454 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 586921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24456 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 97829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24462 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1761337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24466 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 195737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24468 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 440443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24474 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 293701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24478 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 293749)⟩
end Erdos203Work.SmallBound
