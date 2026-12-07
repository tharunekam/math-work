import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0008352 (j : Fin 96) (h : (8352+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(8352+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 8352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 150427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8358 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 451387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8362 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 100357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8364 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8368 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 1071233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 50227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8374 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 100501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 50263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8380 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8386 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 150967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 100669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8398 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 201577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8400 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 134417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 100957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 50503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8418 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 404113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 50539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 50551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8428 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 67433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 50587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8442 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 50683)⟩
end Erdos203Work.SmallBound
