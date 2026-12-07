import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0061344 (j : Fin 96) (h : (61344+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61344+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 61344 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2208421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61348 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6625693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61354 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5890081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61356 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 981713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61360 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4417993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61362 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 736357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61366 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 490937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 245477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61372 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1472953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61374 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 245501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61378 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1104823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61384 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 491081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61390 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 491129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61396 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1473529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61398 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3929537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61402 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8842033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 245621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61410 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 982577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61414 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61416 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3316519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 737053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 368539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61426 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 491417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61428 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3931457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 122867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61434 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 245741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61438 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1966049)⟩
end Erdos203Work.SmallBound
