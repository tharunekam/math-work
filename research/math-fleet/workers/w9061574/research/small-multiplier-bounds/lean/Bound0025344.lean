import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0025344 (j : Fin 96) (h : (25344+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(25344+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 25344 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 405521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25348 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 456283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25350 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1216849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25354 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 202841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25356 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25360 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25362 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 304357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 152203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 152239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25374 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25378 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 812129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 152287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 152311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25386 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 609289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25390 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1828153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25392 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25396 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 914293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 304789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 152419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25404 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 406481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25408 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 457363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 304933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25414 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 203321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25416 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 406673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25420 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 915157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25422 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 152563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25428 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1373167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25434 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25438 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 457903)⟩
end Erdos203Work.SmallBound
