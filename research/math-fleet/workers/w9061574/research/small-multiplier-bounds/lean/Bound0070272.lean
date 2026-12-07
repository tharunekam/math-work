import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0070272 (j : Fin 96) (h : (70272+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70272+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 70272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70276 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 26986369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70282 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70288 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 562313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70290 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3373969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70294 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 562361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70302 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3796363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70306 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1265527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70308 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5062249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70320 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1265779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70324 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 843901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70326 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1687849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70332 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1125329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70336 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7596397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70342 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 844117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70348 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2251169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70350 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2532637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70354 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 562841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70356 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70360 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2251553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70362 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3799603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 422203)⟩
end Erdos203Work.SmallBound
