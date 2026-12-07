import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0044352 (j : Fin 96) (h : (44352+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(44352+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 44352 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 709649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44356 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2395279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44358 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6387697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44362 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1419617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44364 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2129521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44368 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 354953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 532453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44374 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 532501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44376 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 11360513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44380 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 355049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 177533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44386 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2130577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 532669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44394 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 710321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44400 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 799219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44406 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 710513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44410 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1421153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 799507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44418 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 177677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44422 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 533077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44424 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 799651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 533149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44434 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2132881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44436 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2399599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44442 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 533317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266683)⟩
end Erdos203Work.SmallBound
