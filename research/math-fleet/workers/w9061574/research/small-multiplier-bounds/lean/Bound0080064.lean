import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0080064 (j : Fin 96) (h : (80064+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(80064+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 80064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 960829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80086 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1441567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 961069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 961117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 961141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80098 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 640793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80100 6) h)
  · exact ⟨4,4,(by norm_num1 : Nat.Prime 103810897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80104 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2883781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80106 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4325779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80110 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2563553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80112 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1281809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80116 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11536849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 320477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80122 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2563937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80124 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1442251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80128 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 961549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80134 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2564321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80136 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1923289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80140 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 641129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80142 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1282289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80146 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8655877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 961789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80154 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 961861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80158 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160319)⟩
end Erdos203Work.SmallBound
