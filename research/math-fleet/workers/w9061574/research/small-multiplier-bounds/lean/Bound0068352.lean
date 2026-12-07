import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0068352 (j : Fin 96) (h : (68352+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(68352+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 68352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 410119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 410143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68358 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3281233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68364 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1230571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68370 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 14768137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68376 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9846289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68380 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2461717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 410299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 410323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68388 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1231003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 410359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68394 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1094321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 820789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68400 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1094417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 273629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68410 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2189153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68412 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 273653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68416 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7389037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68418 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1642057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68422 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1642153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 410551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 410587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68434 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1231831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 410623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68442 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 273773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68446 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 547577)⟩
end Erdos203Work.SmallBound
