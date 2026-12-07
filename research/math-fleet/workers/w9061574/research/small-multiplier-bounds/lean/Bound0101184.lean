import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0101184 (j : Fin 96) (h : (101184+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(101184+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 101184 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1214221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101188 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3238049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101194 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9714721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101196 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1619153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 202403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101206 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9715873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101208 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101212 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3643669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101214 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1821871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101218 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1821943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101220 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 16397803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101224 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 809801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101230 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3239393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101232 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 19436737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101238 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5466907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101242 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9719329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 404981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101248 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 809993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101250 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4860049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101256 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 405029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101260 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1215133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101262 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1215157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101266 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 810137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1215229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101272 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3240737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101274 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1215301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1215349)⟩
end Erdos203Work.SmallBound
