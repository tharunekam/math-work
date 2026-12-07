import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0013440 (j : Fin 96) (h : (13440+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(13440+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 13440 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 241939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 242227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13458 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 726787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13464 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13468 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 727327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13470 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 242479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 161773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13482 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 485389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 161869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13492 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13494 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 215921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13498 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 647953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13500 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 486037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 81043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13510 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 108089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13512 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1297249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13516 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 729919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13518 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 162229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 162277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 54101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13528 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13530 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1461349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13534 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 243631)⟩
end Erdos203Work.SmallBound
