import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0079392 (j : Fin 96) (h : (79392+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79392+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 79392 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1905433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79396 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3811057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 952789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79408 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2541089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79414 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 952981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1429507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79422 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79426 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 10166657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79434 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79438 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1906537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79444 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 953341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79446 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 317789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79450 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1430119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79458 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3814033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 158927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79464 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5721481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79468 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 40688129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79470 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1430479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79476 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 476887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79482 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1907593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 79484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 79486 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3815377)⟩
end Erdos203Work.SmallBound
