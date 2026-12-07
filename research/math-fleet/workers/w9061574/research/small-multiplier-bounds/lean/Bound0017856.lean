import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0017856 (j : Fin 96) (h : (17856+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(17856+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 17856 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17860 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 642997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17866 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 428809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17868 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 857713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17880 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1716577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17884 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17892 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 286289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17896 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 143177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17902 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 429673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17904 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 966871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17908 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 429817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17910 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17916 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 286673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17920 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 573473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17922 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17928 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 860593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17934 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17938 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 35879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 107671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17946 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 71789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17950 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 143609)⟩
end Erdos203Work.SmallBound
