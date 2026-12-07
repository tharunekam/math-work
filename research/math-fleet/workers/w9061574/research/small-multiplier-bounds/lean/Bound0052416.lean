import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052416 (j : Fin 96) (h : (52416+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52416+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52422 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 838769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52426 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 419417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52434 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1258441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52438 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52440 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1887877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52456 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2832679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52462 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52464 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52468 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 419753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52476 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 839633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 629773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52482 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1259593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52486 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1259689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 944803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52492 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52494 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 839921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52498 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52500 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1890037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52504 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 420041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52506 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1260169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 105023)⟩
end Erdos203Work.SmallBound
