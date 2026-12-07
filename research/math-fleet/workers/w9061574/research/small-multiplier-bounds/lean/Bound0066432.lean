import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0066432 (j : Fin 96) (h : (66432+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(66432+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 66432 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2391589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66436 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 531497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 265757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 265781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66448 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 797389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66450 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1196119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66454 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1196227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66460 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 531689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 797557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66466 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3190417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66468 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4785769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66474 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 797701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66478 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 531833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 398887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66486 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3590299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66490 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3191569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66492 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 797917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66496 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 531977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66498 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9575857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66502 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2394109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66508 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3192433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66514 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2128481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66516 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1197307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66520 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2394757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 266093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 399163)⟩
end Erdos203Work.SmallBound
