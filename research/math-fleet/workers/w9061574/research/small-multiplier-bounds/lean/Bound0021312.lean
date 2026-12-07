import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021312 (j : Fin 96) (h : (21312+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21312+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 255757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21316 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 170537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21318 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1023313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21322 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 255877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 127951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21328 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 170633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 255973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21334 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 256021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21336 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 384067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21340 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21342 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 256117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21346 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 170777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21348 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 256189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 128119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21354 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 341681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21360 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 341777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21364 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 170921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21370 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 128239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21376 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1154359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21382 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 128311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21388 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1026673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 128347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21394 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 171161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21396 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 513529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 256813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21402 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 342449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21406 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 385327)⟩
end Erdos203Work.SmallBound
