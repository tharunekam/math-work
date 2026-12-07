import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007200 (j : Fin 96) (h : (7200+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7200+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7204 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7206 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 172969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7212 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 1558009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7216 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 57737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 86629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7222 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7228 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 173497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7230 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 260317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7240 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 260677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7242 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 521497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7246 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 57977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7248 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 130483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7252 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 87037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7258 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7260 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 87133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7266 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 116273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7272 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 87277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7276 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 58217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7278 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 131023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7282 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 699169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7288 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 58313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7290 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 116657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14591)⟩
end Erdos203Work.SmallBound
