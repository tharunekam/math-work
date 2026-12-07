import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0049248 (j : Fin 96) (h : (49248+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49248+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 49248 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3545929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49254 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 591061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49258 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49266 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 886807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49272 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 788369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49284 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 591421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49288 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 591469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49290 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2365969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49294 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 887311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49296 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4732513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49300 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 394409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49308 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 591709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49314 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49320 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 789137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 295951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49326 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3156929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49332 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1183993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49336 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1776133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49338 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 888103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49342 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3552697)⟩
end Erdos203Work.SmallBound
