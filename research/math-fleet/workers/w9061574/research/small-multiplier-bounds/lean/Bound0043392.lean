import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043392 (j : Fin 96) (h : (43392+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43392+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43392 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43396 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 347177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43398 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1041577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 260419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43404 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 694481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43408 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3125449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 260467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43414 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 520981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 260539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43426 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4690117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43428 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4690333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43432 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2345383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43434 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43438 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 347513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 260647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43444 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 260671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43446 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4170913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43450 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 347609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43452 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1564309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43456 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 14080069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43458 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 782263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43462 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43464 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43466 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43467 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43468 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43470 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3129913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43472 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43473 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43474 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43476 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43478 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43479 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43480 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 347849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43482 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43484 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43485 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43486 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2087377)⟩
end Erdos203Work.SmallBound
