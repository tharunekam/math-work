import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0026400 (j : Fin 96) (h : (26400+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(26400+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 26400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26404 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 211241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26410 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2535457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26412 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 105653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26416 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1268017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26418 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 317029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26422 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 317077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 105701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26430 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 422897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26436 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1427599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26442 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1903897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26446 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 7616737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26448 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1428247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26452 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 317437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26460 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 476299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26470 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 476479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26472 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 635353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 158863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26478 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1429867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26482 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 52967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26484 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1695041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 476803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26490 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 25749253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 26492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 26494 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 476911)⟩
end Erdos203Work.SmallBound
