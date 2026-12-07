import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0065472 (j : Fin 96) (h : (65472+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(65472+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 65472 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2357029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65476 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 21214549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65478 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 261917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65482 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4714777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1178803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65490 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6287137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65494 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1571881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65502 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1048049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65506 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 524057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65508 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 786109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65514 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3537811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65518 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3538027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65520 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1179379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65524 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 524201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65526 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65532 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65536 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2359333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65538 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 786469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65542 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4719097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 786589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 786613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65554 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 131111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1180027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65560 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1180099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65562 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 262253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 393403)⟩
end Erdos203Work.SmallBound
