import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0003168 (j : Fin 96) (h : (3168+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3168+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 3168 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 202817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3172 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 101537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3178 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3184 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 57331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3186 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 50993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3190 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 229753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 38317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3198 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 76777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3208 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 25673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3214 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 102881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3216 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 51473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 38653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3226 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 154897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3232 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 103457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3234 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 12941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3238 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 25913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 6491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3252 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 117109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 19543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 13037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3262 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 39157)⟩
end Erdos203Work.SmallBound
