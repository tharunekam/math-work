import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093504 (j : Fin 96) (h : (93504+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93504+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93504 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 23937281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93508 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5049487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93510 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1122133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 561091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93526 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 748217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93528 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93532 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93534 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1683631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93538 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2244937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93540 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1496657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93544 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 561307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93552 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2245273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 561343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93558 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1684063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93564 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1684171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93570 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 53896897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93574 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5053051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93576 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1497233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93582 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 374333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93586 6) h)
  · exact ⟨1,6,(by norm_num1 : Nat.Prime 136449847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93588 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4492273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93592 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 561559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93594 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1497521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1123189)⟩
end Erdos203Work.SmallBound
