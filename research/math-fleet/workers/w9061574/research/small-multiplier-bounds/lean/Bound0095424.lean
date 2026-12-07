import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0095424 (j : Fin 96) (h : (95424+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95424+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 95424 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13741201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95428 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4580593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 572587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95440 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1145293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 572659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 572683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95448 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1718083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95452 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3436309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95454 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1145461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95458 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 763673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1145533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 572791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1718407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 572827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95472 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2291353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95476 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3437173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95478 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95482 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1145797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95484 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1527761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95490 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1527857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95494 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5156731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95496 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 573007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95502 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1146037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95506 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9168673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95508 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 382037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 382061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95518 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191039)⟩
end Erdos203Work.SmallBound
