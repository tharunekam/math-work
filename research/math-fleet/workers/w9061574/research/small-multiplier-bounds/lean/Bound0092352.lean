import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0092352 (j : Fin 96) (h : (92352+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92352+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 92352 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6649417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92356 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2216569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92358 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6649849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92364 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1662571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92368 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 738953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1108453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92374 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1108501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 554263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1108573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 554299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92386 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8869153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 369557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92392 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1108717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 369581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92398 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1663183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92400 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1663219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 554431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92406 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1478513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1108957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 554503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92418 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2218057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92422 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3327229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92424 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2218201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92430 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3327517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 554611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92436 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1663867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92440 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9983629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92442 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1479089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92446 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4437457)⟩
end Erdos203Work.SmallBound
