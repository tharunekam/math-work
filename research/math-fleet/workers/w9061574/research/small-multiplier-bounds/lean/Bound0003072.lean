import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0003072 (j : Fin 96) (h : (3072+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3072+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 3072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 18439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3076 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 73849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3078 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 73897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 36997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3084 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 37021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3088 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 55603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3090 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 55639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3094 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 55711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 18583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 55927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 18679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 18691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3118 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 24953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3120 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 49937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3124 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 37501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3126 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 50033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3132 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 50129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3136 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 25097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3138 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 56503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3142 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3144 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 50321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3150 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 37813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3156 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 50513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3162 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3166 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 114013)⟩
end Erdos203Work.SmallBound
