import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0059232 (j : Fin 96) (h : (59232+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(59232+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 59232 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 947729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59236 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1066267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1421737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59242 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 710917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 236981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59248 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 710989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59254 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1896161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59256 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2133253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59260 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 711133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59262 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 237053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59266 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 474137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59268 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4267369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59272 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1896737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59274 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59278 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1067023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59280 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4268233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59292 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 237173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 711589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59304 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1067491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 118619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59316 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1067707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59320 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 474569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 355939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 59324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 59326 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2135773)⟩
end Erdos203Work.SmallBound
