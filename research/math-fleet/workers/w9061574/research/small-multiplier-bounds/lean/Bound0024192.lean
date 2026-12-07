import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024192 (j : Fin 96) (h : (24192+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24192+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 290317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24196 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 193577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24198 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 290509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24214 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1162321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24220 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 871957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24226 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 436087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24228 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1308367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24234 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 290821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24238 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24240 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 387857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24246 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 96989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24250 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 291013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24252 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 291037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24258 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1164433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24264 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 873541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 291253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24274 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 582601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24276 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 582649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 48563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24282 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 388529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 145723)⟩
end Erdos203Work.SmallBound
