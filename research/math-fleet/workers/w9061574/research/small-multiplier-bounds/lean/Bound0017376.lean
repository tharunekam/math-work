import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0017376 (j : Fin 96) (h : (17376+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(17376+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 17376 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 938359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17380 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17382 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 625789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17392 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 2817667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17394 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 278321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17398 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 417577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17400 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 313219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17404 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 139241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17406 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1114049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 208933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17412 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 313507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17418 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17422 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17428 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 557729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17430 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 209173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17448 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 942247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17452 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 558497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 69821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 209533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17464 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 139721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 104827)⟩
end Erdos203Work.SmallBound
