import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045504 (j : Fin 96) (h : (45504+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45504+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45504 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4914541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 273067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45514 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 819271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45516 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 819307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 273127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45522 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 728369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45526 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 819487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45528 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 546349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45532 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 14752693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45540 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 819739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 273271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 273283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 546613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45552 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1093273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45556 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1640053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 546709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45570 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 820279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45576 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45582 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 182333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45586 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1094089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45588 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2461807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45592 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2462023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45594 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 820711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45598 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91199)⟩
end Erdos203Work.SmallBound
