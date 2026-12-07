import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0005472 (j : Fin 96) (h : (5472+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(5472+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 5472 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 21893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5476 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 131449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5478 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 131497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5482 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 197389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 10979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5490 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 197677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 32983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5502 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5506 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 132169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5508 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 33091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5518 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 176609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5520 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 88337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 33151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5526 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5530 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 44249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5532 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 33223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5538 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5544 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 66541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5548 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 266353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5550 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 88817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 33331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 22229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 66733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5562 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 89009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 33403)⟩
end Erdos203Work.SmallBound
