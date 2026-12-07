import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040032 (j : Fin 96) (h : (40032+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40032+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40032 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 640529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40036 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 960889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 720703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 240259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 240271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40048 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1922353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40050 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1441837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40056 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1442053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40060 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4326589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40066 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 721207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 721243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40074 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 721351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40078 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1282529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40080 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3847777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40084 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 481021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40086 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2565569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 481093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40096 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5132417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40098 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 240631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40108 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 962617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40110 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2887993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40116 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 641873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 240727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 240739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 240763)⟩
end Erdos203Work.SmallBound
