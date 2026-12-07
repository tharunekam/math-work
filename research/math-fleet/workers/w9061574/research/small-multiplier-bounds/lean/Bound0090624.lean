import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0090624 (j : Fin 96) (h : (90624+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(90624+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 90624 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4893751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90628 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2175097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90636 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3262933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1087789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90652 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3263509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90654 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1087861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90658 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 725273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 543967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90664 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 725321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90666 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4896019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1088053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90676 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4896559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90678 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90682 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 544099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 362741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90688 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2902049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90690 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1088293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 544171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 544183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90700 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1088413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90702 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1451249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90706 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8707873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90708 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5805377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 544279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90714 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1632871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90718 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181439)⟩
end Erdos203Work.SmallBound
