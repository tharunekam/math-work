import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0035808 (j : Fin 96) (h : (35808+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(35808+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 35808 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 644563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35812 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 859513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35818 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 286553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35820 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 429853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35824 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 429901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35826 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 859849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35830 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35832 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35836 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 286697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35842 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3440929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35844 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1935631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35850 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1290637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 215143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 430333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35862 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 215179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35866 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 860809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35868 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35872 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 215239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35874 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35878 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3874933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35880 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3444577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35884 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1291861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35886 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3445153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35890 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 646039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35892 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 143573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35896 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 646147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 430789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71807)⟩
end Erdos203Work.SmallBound
