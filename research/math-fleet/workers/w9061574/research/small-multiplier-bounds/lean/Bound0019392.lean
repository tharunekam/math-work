import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019392 (j : Fin 96) (h : (19392+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19392+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19392 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19396 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 465529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19398 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 349183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19402 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1047763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19408 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 2484353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19410 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 310577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19414 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 116491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 349507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19420 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 349579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 116539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19426 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 699373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19428 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 932593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19434 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 233221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19438 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 349903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19440 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 233293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19446 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 311153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19456 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 155657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 233509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 233557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 116791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19468 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 350443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 116827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19474 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 155801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19476 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 350587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19480 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 155849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19482 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 77933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 116923)⟩
end Erdos203Work.SmallBound
