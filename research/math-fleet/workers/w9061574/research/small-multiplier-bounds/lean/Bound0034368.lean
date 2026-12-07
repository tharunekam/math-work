import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0034368 (j : Fin 96) (h : (34368+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(34368+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 34368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 137477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34372 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 7424569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 206251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34378 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 618823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34380 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 618859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34386 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1650577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 206347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34392 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 137573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 206383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 137597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 206419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34404 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2201921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 206467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34414 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 275321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34416 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1239013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 206527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34422 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 826153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34426 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 619687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34428 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1859167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34432 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 413197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34434 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 550961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34438 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34440 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 413293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34444 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34446 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 826729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34452 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2480617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34456 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 275657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34458 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1654033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 68927)⟩
end Erdos203Work.SmallBound
