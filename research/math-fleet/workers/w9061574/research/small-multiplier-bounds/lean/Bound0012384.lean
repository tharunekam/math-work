import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012384 (j : Fin 96) (h : (12384+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12384+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 148669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12390 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 148693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12394 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 297481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12400 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 223219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12402 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 49613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 99257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12408 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 893449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 148957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12414 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 198641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12418 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 223543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12426 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 198833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12432 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 149197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12436 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12438 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 49757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12442 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1791793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12444 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 149341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12448 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 298777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12456 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 199313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12460 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12462 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 49853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12466 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1346437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12468 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 49877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12472 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 399137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12474 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 199601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12478 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 99833)⟩
end Erdos203Work.SmallBound
