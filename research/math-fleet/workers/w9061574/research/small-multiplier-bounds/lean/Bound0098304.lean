import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098304 (j : Fin 96) (h : (98304+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98304+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98304 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15925411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98308 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1769563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98310 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1179733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98314 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2359561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 589903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98322 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5309443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98326 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2359849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98328 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5309767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98332 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2359993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98334 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9440161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98338 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4720273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98340 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1180093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98344 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 590071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98346 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1573553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98350 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3147233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 393413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1770427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98358 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1770463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98364 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1180381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98370 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1573937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 590263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98380 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1770859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98382 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1574129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 590323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 393557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98392 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9445729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 393581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196799)⟩
end Erdos203Work.SmallBound
