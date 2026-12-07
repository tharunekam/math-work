import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0066624 (j : Fin 96) (h : (66624+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(66624+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 66624 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1066001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66628 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 533033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66634 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66642 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3598723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66646 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 533177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 799789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66652 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 799837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66654 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2399581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66658 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66660 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1066577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66664 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 533321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66666 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1200007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 800053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66672 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 800077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66676 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1200187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66678 6) h)
  · exact ⟨6,3,(by norm_num1 : Nat.Prime 115221313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66682 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1600393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 800221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66690 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1067057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66696 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4268609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66700 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66702 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4268993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 400243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66708 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 800557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 400291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66718 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 133439)⟩
end Erdos203Work.SmallBound
