import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0063360 (j : Fin 96) (h : (63360+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(63360+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 63360 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4561993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63364 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1140571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63370 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63376 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1140787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 760549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63388 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 507113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63390 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 760693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63394 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 24343681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 760813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63406 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1521769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63412 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63418 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63420 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 30822607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63430 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2029793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63432 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63438 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 54811297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63442 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6090529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63444 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1522681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63448 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 507593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63454 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 507641)⟩
end Erdos203Work.SmallBound
