import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0090048 (j : Fin 96) (h : (90048+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(90048+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 90048 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90052 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4862863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90054 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1080661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90058 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2161417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90066 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4323217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90070 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 720569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90076 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 720617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90082 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2882657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90084 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90090 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1621639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90094 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4324561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90096 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1441553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90100 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1621819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90106 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 720857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90108 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5766977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90120 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14599603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90124 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90132 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2163193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90138 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5768897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90142 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180287)⟩
end Erdos203Work.SmallBound
