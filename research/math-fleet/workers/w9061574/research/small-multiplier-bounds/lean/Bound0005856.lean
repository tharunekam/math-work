import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0005856 (j : Fin 96) (h : (5856+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(5856+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 5856 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 210853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5860 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 46889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5862 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 93809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5866 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 105607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 70429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5872 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 422857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 35251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 70549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5880 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 70573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 35311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 70717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5896 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 141529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5898 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 377537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5904 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 106291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5908 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 106363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5910 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 1276777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5916 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 35527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5922 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 213229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5926 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 47417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5928 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 142297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5934 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5938 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 47513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5940 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 71293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 35671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5946 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11903)⟩
end Erdos203Work.SmallBound
