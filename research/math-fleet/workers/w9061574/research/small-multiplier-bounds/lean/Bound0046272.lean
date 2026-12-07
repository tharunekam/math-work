import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0046272 (j : Fin 96) (h : (46272+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46272+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 46272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 555349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46282 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46284 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 555421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46288 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 23699969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46294 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1111081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46300 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 30003049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46302 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 555637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46306 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1667053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46308 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 833563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46320 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 555853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46324 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1111801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46326 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46330 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1667917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46336 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1668133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 556069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46342 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4448929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46344 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 278071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46350 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5005909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46354 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 556261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46356 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46360 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46362 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 741809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46366 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 834607)⟩
end Erdos203Work.SmallBound
