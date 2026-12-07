import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091392 (j : Fin 96) (h : (91392+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91392+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91392 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3290149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91396 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8774113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91398 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1645183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91402 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2193673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91404 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1096861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91408 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1645363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91410 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3290797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91414 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1096981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 365669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91420 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 731369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91422 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8776609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91426 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3291373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91428 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4937167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91434 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1097221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91438 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2194537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91440 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1097293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 548671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91446 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1463153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 548707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 548719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91456 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8779873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91458 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 365837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 548791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91468 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1646443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 548827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91474 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 548851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91476 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5854529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91480 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4391089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91482 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 365933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91486 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 11710337)⟩
end Erdos203Work.SmallBound
