import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0029280 (j : Fin 96) (h : (29280+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(29280+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 29280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29284 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 234281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29290 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1054477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29298 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 28478629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29302 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1054909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29304 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 351661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29308 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 234473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29310 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 351733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29314 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29320 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1407409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29328 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 703897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29332 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 25343713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29334 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 352021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29338 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 176047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29344 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 704281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29346 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29350 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 234809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29356 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 704569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 117437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 176191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29368 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 704857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 176227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29374 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 940001)⟩
end Erdos203Work.SmallBound
