import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0042432 (j : Fin 96) (h : (42432+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(42432+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 42432 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 169733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42438 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2037073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42444 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 764011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42448 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 509389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 509413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42456 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2717249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42460 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4076257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42462 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 509557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42468 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1019257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42474 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 764551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42478 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 764623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42484 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42486 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 679793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42490 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 764839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 254959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42496 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 764947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42498 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 509989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 170021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42508 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 340073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42510 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 680177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42514 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 340121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42516 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 765307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 255127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42522 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1530829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42526 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 765487)⟩
end Erdos203Work.SmallBound
