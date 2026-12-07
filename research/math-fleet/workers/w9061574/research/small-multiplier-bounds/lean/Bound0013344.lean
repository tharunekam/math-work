import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0013344 (j : Fin 96) (h : (13344+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(13344+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 13344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13356 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 213713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13360 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13366 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 106937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13368 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 641713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13378 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 160621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13386 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13390 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13392 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 964297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13396 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 723439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13402 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 482509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13404 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 160861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13408 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 107273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 160933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13414 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13416 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 214673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13422 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13426 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 241687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13428 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 53717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 80611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13438 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26879)⟩
end Erdos203Work.SmallBound
