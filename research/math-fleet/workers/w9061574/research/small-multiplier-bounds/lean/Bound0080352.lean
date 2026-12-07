import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0080352 (j : Fin 96) (h : (80352+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(80352+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 80352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 321413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1446427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 964309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80364 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1285841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80374 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 321509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80380 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2893717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80382 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 20578049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80388 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1447003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80398 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2572769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80404 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 964861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80406 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1286513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 964933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80412 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1929913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1447507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80418 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1447543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80424 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 965101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80428 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1930297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80430 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1447759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80434 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4343491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80436 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1447867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482683)⟩
end Erdos203Work.SmallBound
