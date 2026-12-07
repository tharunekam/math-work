import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081408 (j : Fin 96) (h : (81408+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81408+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81408 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 976909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 976957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81414 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4396411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81418 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81420 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1302737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81424 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 651401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81426 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81430 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 46904257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81432 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1302929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81436 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1954489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 977269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81442 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4397923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81448 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 15638209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 977413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81454 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 651641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81460 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 651689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81462 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81466 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1466407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81472 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81474 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81478 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3910993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81480 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1466659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81484 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81486 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1303793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81496 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4400839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81498 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1955977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 489019)⟩
end Erdos203Work.SmallBound
