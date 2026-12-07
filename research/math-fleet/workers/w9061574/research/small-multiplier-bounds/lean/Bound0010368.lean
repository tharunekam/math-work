import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0010368 (j : Fin 96) (h : (10368+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(10368+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 10368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 124429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10374 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 373501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10378 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10380 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 186859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10386 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10392 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 124717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10402 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10408 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 83273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10414 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 124981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10416 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 125053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 125149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10432 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 125197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10434 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 125221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10438 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10440 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 751753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10442 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10443 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10444 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 83561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10448 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10449 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10450 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10452 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10454 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10455 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10458 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 125509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10460 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10461 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10462 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1004449)⟩
end Erdos203Work.SmallBound
