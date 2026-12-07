import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067392 (j : Fin 96) (h : (67392+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67392+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67392 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67396 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 21836629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67402 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 404431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67408 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1617817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67410 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7280389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67414 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 539321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67416 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1078673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 404527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 404539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67426 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6472993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67428 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7282333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67434 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 269741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 809269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67440 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1213939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 404671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67446 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1079153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67450 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2158433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67452 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 809437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67456 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2428453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67458 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3238033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67462 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 404779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67464 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 809581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 809629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 404827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67476 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1079633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67480 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 539849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67482 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 809797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67486 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 539897)⟩
end Erdos203Work.SmallBound
