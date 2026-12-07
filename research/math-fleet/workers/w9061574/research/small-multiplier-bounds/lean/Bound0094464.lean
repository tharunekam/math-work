import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0094464 (j : Fin 96) (h : (94464+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(94464+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 94464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1133653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 566851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94476 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1511633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94480 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1700659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94482 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6046913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94486 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1700767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94488 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2267737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94492 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5102623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 377981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94498 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94500 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1701019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94506 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1512113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 567067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94512 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1512209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94516 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1701307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94518 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4536913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94522 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3024737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94528 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1701523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 567187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94534 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 756281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94540 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 18151873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94542 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1134517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94546 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2269129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94548 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10211293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94552 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 567319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94554 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1701991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1134709)⟩
end Erdos203Work.SmallBound
