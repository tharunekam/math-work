import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002976 (j : Fin 96) (h : (2976+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2976+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2980 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 95393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 17923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 35869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2992 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 11981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2998 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 23993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3000 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 36013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 18043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3010 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 96353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3012 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 72313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3016 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 24137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 36229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3024 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3028 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 163567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 36373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3034 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 18211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3036 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3040 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 24329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3042 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 219097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3046 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 438769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3048 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 36637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3054 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 329941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3058 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 24473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 18367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3064 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3070 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6143)⟩
end Erdos203Work.SmallBound
