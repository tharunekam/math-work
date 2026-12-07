import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057504 (j : Fin 96) (h : (57504+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57504+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57504 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2070181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57510 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57514 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2760721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57516 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 920273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57520 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1035379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57526 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 460217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57528 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57532 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57534 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 920561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57540 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 690493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1036027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57558 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2762833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57564 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4144681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57568 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3108727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57570 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 16580449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57576 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 690997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57586 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 460697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57592 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1842977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57598 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 460793)⟩
end Erdos203Work.SmallBound
