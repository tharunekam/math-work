import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064416 (j : Fin 96) (h : (64416+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64416+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64416 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2319013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64420 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 515369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64422 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4638457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64426 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 20874349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 257717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64432 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1546393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 386611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64438 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 386647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64444 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 773341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64446 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1546729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 386719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64456 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1160227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 257837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64462 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9282673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64464 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 257861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64470 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1160479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64476 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1031633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 386887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64482 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1031729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64486 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6964597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 773869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64492 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 128987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 257981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64498 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 515993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 387007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64506 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2322253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64510 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129023)⟩
end Erdos203Work.SmallBound
