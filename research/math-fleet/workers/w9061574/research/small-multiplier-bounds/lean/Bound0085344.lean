import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0085344 (j : Fin 96) (h : (85344+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(85344+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 85344 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1536211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85348 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1024189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85350 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6145273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85356 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2048569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85362 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1024357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85366 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4097617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 341477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1024477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85374 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 341501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85378 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85386 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3073933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85390 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 683129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85392 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1366289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85396 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1537147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 341597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85404 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1366481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85408 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 683273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85414 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2049961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85420 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85422 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1366769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85426 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 10934657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1025149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85432 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1025197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85434 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4100881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85438 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 683513)⟩
end Erdos203Work.SmallBound
