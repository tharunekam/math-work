import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055200 (j : Fin 96) (h : (55200+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55200+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55206 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1324969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55210 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3975193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55212 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 883409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55216 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 441737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 662773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55234 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2651281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55242 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55246 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 994447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55248 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1325977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55252 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55258 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 994663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55260 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 994699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55264 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 442121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55272 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 663349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55282 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55288 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2653873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55290 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2653969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55294 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 663541)⟩
end Erdos203Work.SmallBound
