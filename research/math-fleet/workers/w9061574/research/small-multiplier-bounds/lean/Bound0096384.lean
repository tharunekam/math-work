import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096384 (j : Fin 96) (h : (96384+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96384+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96388 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 37013377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96390 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9253537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96394 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 385589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96406 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2313769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96408 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4627633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96412 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 20825209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 385661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96418 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10413253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1157053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96424 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 771401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96426 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 385709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96432 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5207383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96436 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4628977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96438 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5207707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96444 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1157341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96448 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2314777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96450 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1157413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96454 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1736191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96456 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2314969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96462 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 385877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96474 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 385901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96478 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1157749)⟩
end Erdos203Work.SmallBound
