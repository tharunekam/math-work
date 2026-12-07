import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0027072 (j : Fin 96) (h : (27072+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27072+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 27072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 108293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27076 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 216617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27078 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 324949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27082 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27084 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 325021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27088 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 487603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 325093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27094 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 216761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27096 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 650329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27100 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 487819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 108413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27106 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2602273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27108 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 325309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27112 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 867617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 108461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27118 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 488143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 162727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27126 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 488287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 162787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27132 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 108533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 162823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27138 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 108557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27142 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27144 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 488611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27148 6) h)
  · exact ⟨10,1,(by norm_num1 : Nat.Prime 83401729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 162907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27156 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 488827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 54323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27162 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 325957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 163003)⟩
end Erdos203Work.SmallBound
