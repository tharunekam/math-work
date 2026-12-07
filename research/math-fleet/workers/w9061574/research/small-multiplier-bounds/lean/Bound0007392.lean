import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007392 (j : Fin 96) (h : (7392+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7392+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7392 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 44383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 88789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7402 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 236897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7404 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 88861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7408 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 59273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7410 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 266797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7422 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 267229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 44563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7434 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7438 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 44647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 89413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7452 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 178873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 134227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7462 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 403003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7464 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 134371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 89653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7476 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 119633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 44887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7482 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 89797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7486 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 179689)⟩
end Erdos203Work.SmallBound
