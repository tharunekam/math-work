import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0095232 (j : Fin 96) (h : (95232+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95232+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 95232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95236 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 761897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95238 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 380957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95242 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1142917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95248 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 761993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95250 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1143013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95256 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1524113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95260 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95272 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2286553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95274 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1524401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95278 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 762233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95280 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1715059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95284 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2286841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1715167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1143589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95308 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3049889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95314 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9150241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95320 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 12201089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 571939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95326 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1715887)⟩
end Erdos203Work.SmallBound
