import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0101280 (j : Fin 96) (h : (101280+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(101280+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 101280 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1620497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101284 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 810281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101290 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9723937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101292 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5469823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101296 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 810377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101298 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1823383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 405221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101308 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 810473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101310 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1620977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101314 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1823671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 405269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101320 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1215853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 607939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101326 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3647773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101328 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7295689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 202667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 405341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101338 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 202679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101340 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1621457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101344 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5472631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101346 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3648493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101350 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 810809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 405413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101356 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4865137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 405437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101362 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9730849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 608191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101368 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 14597137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101370 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1824679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 101372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 101374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 202751)⟩
end Erdos203Work.SmallBound
