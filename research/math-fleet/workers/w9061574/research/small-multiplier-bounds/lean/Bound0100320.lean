import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100320 (j : Fin 96) (h : (100320+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100320+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100320 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10834669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100324 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1203901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100326 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100330 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 802649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100332 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 21671929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100336 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 12843137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100338 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6421697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100342 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1204117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100350 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4816849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100354 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3612781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 602143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100360 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 602179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100366 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 48778363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 401477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1204477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100374 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6424001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100378 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7227289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100380 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1606097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100386 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4818577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100390 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7228153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100392 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1606289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 602383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100398 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4819153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100402 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 200807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 602431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100408 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 803273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100410 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4819729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100414 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1204981)⟩
end Erdos203Work.SmallBound
