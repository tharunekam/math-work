import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088224 (j : Fin 96) (h : (88224+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88224+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88224 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1588051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1058773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 529411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88240 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8471137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88242 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88246 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4765339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88248 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2117977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 353021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88258 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1588663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88260 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3177397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 353069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88270 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1588879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88272 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5649473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88276 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1588987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 353117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88282 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6356377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88284 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2118841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88288 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 706313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 529747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88296 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1412753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 529807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 529819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88306 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8477473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88308 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 353237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1059757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88314 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1589671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88318 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4769227)⟩
end Erdos203Work.SmallBound
