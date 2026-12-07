import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0017280 (j : Fin 96) (h : (17280+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(17280+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 17280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17284 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1244521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17286 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17292 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 207517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17296 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 311347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17298 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17308 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 207709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17314 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17320 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 138569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17322 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 207877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 103963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17328 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17338 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17344 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 208141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17346 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17350 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 312427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 208309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17364 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 416761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17370 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 312679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17374 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 208501)⟩
end Erdos203Work.SmallBound
