import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0022464 (j : Fin 96) (h : (22464+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(22464+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 22464 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 359441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22470 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 808957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 134851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22476 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 89909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22482 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1618777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 134923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22488 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1079473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22492 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 44987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22494 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 539881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22498 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 404983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22504 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 405091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22510 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 270133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22512 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22516 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 180137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 270229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22522 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1621657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22524 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22528 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 180233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22530 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 360497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22542 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 90197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22552 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 135319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22554 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 405991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 22556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 22558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 45119)⟩
end Erdos203Work.SmallBound
