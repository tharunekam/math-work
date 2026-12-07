import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088416 (j : Fin 96) (h : (88416+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88416+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1591507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 530527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 530539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88426 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4244497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1061149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 530599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88434 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2122441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88438 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2830049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88440 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3183877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88444 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 707561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88446 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1592047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 353813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 530743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1061509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88464 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1415441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88468 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 707753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88470 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3184957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88476 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5662529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88480 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 707849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88482 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5662913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88486 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4247377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1061869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88492 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1061917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88494 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2123881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88498 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6371929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88500 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1062013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 531043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88510 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1593199)⟩
end Erdos203Work.SmallBound
