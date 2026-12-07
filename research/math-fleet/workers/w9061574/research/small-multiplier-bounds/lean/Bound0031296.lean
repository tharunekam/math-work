import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031296 (j : Fin 96) (h : (31296+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31296+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31296 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1126693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31302 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 751273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31308 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 375709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31314 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 187987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31332 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 375997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31336 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1692199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31338 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 564103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31344 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 752281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31348 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 250793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 188107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31354 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 250841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31356 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31360 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 62723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 125453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31366 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 564607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31368 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 564643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 376477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31374 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 376501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31378 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 251033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 376573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 188311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 188323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31390 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 565039)⟩
end Erdos203Work.SmallBound
