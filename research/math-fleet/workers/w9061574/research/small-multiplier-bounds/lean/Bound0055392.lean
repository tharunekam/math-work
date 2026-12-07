import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055392 (j : Fin 96) (h : (55392+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55392+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55392 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3988297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55396 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 997147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 664789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55402 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 332467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55414 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1773281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55416 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1330009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55420 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 443369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55422 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3547073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55426 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1330249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55432 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1330393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 332611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55438 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55440 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 665293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55444 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 443561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55446 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 887153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55450 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 443609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 332743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55458 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3993049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 332791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55470 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5325217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55476 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 332887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55482 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3994777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55486 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2996299)⟩
end Erdos203Work.SmallBound
