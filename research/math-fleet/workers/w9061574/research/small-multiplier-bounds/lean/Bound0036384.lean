import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036384 (j : Fin 96) (h : (36384+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36384+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 436621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36388 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 291113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36390 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 436693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36400 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 291209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 291257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36418 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1748113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36426 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36430 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 35410933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36442 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1967923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36444 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 874681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36448 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 437389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 437413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36454 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36456 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 437557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 656407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 437629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36474 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2334401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36478 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 72959)⟩
end Erdos203Work.SmallBound
