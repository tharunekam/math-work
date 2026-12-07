import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026304 (j : Fin 96) (h : (26304+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26304+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26308 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 841889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 157867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26314 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 105269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26320 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 3369089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26322 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 631753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26326 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 473887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 315949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 105341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26338 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 210713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26346 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 105389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26350 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 210809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26352 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 632473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 105437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26364 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 474571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 316429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26374 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 316501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 105509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26380 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 211049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 105533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26386 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 211097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 105557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26398 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 211193)⟩
end Erdos203Work.SmallBound
