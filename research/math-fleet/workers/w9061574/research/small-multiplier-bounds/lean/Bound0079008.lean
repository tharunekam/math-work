import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079008 (j : Fin 96) (h : (79008+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79008+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79008 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 316037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79012 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1896313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79014 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3792721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 632153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79026 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 316109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79030 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2528993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 316133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79038 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 948469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79042 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 948517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79044 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5058881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79048 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 632393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79054 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1422991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79060 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2529953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79062 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79066 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2846413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1423243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79072 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 948877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 316301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79078 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8540533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 948973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79084 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 949021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79086 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1265393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 316373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79098 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3796753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 474619)⟩
end Erdos203Work.SmallBound
