import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0030432 (j : Fin 96) (h : (30432+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30432+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 30432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30436 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1095733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30438 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 730537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30444 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1644031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 365413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30454 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 365461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30456 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 487313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30462 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30468 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 731257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30478 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 365749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30484 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 975521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30490 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1463569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30492 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 487889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30496 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1097893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30498 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30502 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30508 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 549163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 183067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30514 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30516 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 122069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 61043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30522 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 366277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30526 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 244217)⟩
end Erdos203Work.SmallBound
