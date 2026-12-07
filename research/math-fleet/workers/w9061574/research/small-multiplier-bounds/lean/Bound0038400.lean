import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038400 (j : Fin 96) (h : (38400+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38400+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 460813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 230431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38406 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1843537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 230467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 230479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38416 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 307337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38418 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 922057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38422 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 153701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38428 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 691723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38430 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 691759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 153749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38442 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 461317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 230683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38448 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2768329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38454 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 692191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 230767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38464 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 461581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38466 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 615473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38470 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38472 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 461677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 230863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38478 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1846993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38482 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1231457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38484 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 153941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38488 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1847473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38490 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6235543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38494 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76991)⟩
end Erdos203Work.SmallBound
