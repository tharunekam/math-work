import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009024 (j : Fin 96) (h : (9024+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9024+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9030 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 144497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9034 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 108421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9036 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 144593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9040 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 162739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9042 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 108517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 162847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9048 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 434353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9058 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9064 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 36269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9070 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 36293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9076 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 72617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9078 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 108949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9084 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 36341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9088 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 218137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9096 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 36389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9100 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 163819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9102 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 3495553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 163927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9108 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 655849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 54679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9114 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 164071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9118 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 72953)⟩
end Erdos203Work.SmallBound
