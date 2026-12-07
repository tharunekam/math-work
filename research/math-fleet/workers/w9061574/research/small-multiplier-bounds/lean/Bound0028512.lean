import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028512 (j : Fin 96) (h : (28512+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28512+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 171079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 171103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28518 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 114077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28522 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28524 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1369201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28530 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 342373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28534 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 228281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28536 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 684889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28540 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 513739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28542 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1027549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28546 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1027693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 114197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 114221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28560 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 342733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 114269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28570 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 171439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28576 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 228617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 342949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28582 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 914657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28584 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 514531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28590 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 514639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28594 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 171583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 343237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28606 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1373137)⟩
end Erdos203Work.SmallBound
