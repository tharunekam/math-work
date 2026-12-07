import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019200 (j : Fin 96) (h : (19200+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19200+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19200 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3110563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19204 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 153641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19206 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 76829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19210 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 153689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 115279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 115303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19218 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 461257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19222 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19224 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 346051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 230773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19234 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 615521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 76949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19240 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 153929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 115459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19246 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 346447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19248 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 461977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19252 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 462073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19254 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 308081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19258 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 154073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19260 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 346699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19264 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 462361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19272 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 115663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 231349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19282 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19288 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 154313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 231493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 115771)⟩
end Erdos203Work.SmallBound
