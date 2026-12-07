import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086304 (j : Fin 96) (h : (86304+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86304+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 345221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86310 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1035733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86314 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1035781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86316 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1553707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86322 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2071753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86326 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1553887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1035949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 517999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86334 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4144081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1036069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 518047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86344 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4662631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 518083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86350 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1036213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 345413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86356 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2072569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86358 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2072617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 518179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86364 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 345461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86368 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 690953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86370 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4145809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86376 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12438289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86380 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8292577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 345533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86386 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4146577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1036669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 172787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 345581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86398 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 691193)⟩
end Erdos203Work.SmallBound
