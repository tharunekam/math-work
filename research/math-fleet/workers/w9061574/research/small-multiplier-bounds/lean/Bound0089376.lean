import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0089376 (j : Fin 96) (h : (89376+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89376+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 89376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 357509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89382 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2145193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89388 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2145337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89392 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2145433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89394 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1430321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89404 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2145721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89412 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 357653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1609507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89418 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 357677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89422 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1073077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89424 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1430801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89430 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6439033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89434 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1073221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89436 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1430993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89440 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2862113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89442 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2146633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89446 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 715577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89448 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1610083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89454 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1073461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1073509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89460 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1431377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89464 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89470 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9662869)⟩
end Erdos203Work.SmallBound
