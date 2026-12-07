import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0094272 (j : Fin 96) (h : (94272+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(94272+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 94272 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 45816679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94276 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 754217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94278 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4525393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94282 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1131397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94284 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1131421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94290 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3394477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 565771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94296 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1508753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94302 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2263273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94306 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2263369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94308 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4526833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94312 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3395269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 565891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1131829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94320 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10186669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94324 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2263801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94326 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1697887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1131973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94332 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1131997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94338 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 61131673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94344 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1132141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94348 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3019169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1698427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94360 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1132333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94366 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 754937)⟩
end Erdos203Work.SmallBound
