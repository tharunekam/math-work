import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060480 (j : Fin 96) (h : (60480+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60480+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60480 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4354633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60486 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 19597789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60490 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 483929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60492 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60498 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9800839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60502 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60504 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1089091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 363067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60514 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 726181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 242069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60520 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4357513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 242093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60526 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5810593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60528 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1089523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60532 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 363211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60538 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 726469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60540 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2179477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 363271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60546 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1453129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60550 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1089919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60552 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2179909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 363343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60558 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3270187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 363379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 242261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 726853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121151)⟩
end Erdos203Work.SmallBound
