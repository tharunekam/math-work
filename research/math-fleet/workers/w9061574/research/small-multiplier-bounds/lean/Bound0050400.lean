import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050400 (j : Fin 96) (h : (50400+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50400+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50400 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4838497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50412 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 907507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50418 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2420113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50422 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50424 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50428 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 403433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 302587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50434 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 605221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50436 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1815733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 302647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50442 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 807089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50446 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 403577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50448 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 605509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 302767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50464 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50466 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 807473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50470 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50472 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50476 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 403817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50478 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 908623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50482 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1211593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50484 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 908731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50488 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1211737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50490 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 605893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 302971)⟩
end Erdos203Work.SmallBound
