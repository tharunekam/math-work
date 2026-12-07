import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0077856 (j : Fin 96) (h : (77856+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(77856+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 77856 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1868569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77860 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77862 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 311453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77866 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1401607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77868 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 934429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77872 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77874 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3738001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77878 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1401823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77880 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3738289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77884 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3738481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77886 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8411797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77892 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1869433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77896 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1402147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77898 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1869577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77902 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 934837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 467431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 934909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77910 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1402399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 467491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 467503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 467527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77922 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4207843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77926 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 623417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77928 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 935149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 935197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 467611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77938 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9976193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77940 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3741169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 155891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77946 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2806093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 935413)⟩
end Erdos203Work.SmallBound
