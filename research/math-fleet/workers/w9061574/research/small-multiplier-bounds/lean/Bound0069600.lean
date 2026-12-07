import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069600 (j : Fin 96) (h : (69600+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69600+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69600 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 835213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69610 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 11276983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69612 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1113809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69616 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3341617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69618 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1670857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1670953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 278501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69628 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 557033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69630 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2506717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 278549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69640 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7521229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 835717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 835789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69652 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 13373377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 417931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69658 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 557273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69660 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1114577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69664 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 557321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69666 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1672009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69672 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4459073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69676 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 33863023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69678 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 278717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 139367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69684 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 278741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69688 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10035217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69690 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1115057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69694 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3345361)⟩
end Erdos203Work.SmallBound
