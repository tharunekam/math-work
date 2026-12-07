import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0035424 (j : Fin 96) (h : (35424+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(35424+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 35424 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 425101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 425149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 212587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35434 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 637831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35436 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 10205857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35440 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 637939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35442 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 212683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35448 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1914247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35452 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 6806977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35454 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1701841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 425533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 212791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35466 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 851209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 212827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35472 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 567569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35476 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 283817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35478 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35482 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5109553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35484 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35490 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 567857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35494 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35496 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1703857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35500 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3834109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35508 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 11504917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35512 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 213079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 142061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35518 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 71039)⟩
end Erdos203Work.SmallBound
