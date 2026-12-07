import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040416 (j : Fin 96) (h : (40416+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40416+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40416 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3880033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40420 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 323369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40422 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2587073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40426 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1455373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 161717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40432 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1293857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40434 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 161741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40438 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 970537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 242647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40444 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3882721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40446 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 728047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40450 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2912473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40452 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 485437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40456 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 970969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 485509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40462 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 242779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40464 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 647441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40468 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 26223913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40470 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2913913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40474 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 323801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 242863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40480 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40482 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1457389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 242923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40488 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 161957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40492 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 971833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 242971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40498 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 971977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40500 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 729019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 243031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40506 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1458253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81023)⟩
end Erdos203Work.SmallBound
