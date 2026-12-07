import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038880 (j : Fin 96) (h : (38880+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38880+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38880 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 466573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38884 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 699931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 233323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 466717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38896 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 311177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38898 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2800729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 233419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 155621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 466909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38910 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 622577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38914 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 700471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38916 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 934009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38920 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2802313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38922 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 155693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38926 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 4982657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38928 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 155717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38934 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 155741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38938 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 934537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38940 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 467293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38944 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 311561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 233683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38950 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 311609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 467437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 233743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38958 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5610097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 467557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38964 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 155861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38968 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 467629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38970 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 623537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38974 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 77951)⟩
end Erdos203Work.SmallBound
