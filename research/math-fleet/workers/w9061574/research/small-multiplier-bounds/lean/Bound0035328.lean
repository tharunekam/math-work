import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0035328 (j : Fin 96) (h : (35328+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(35328+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 35328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 423949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35334 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 565361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35338 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 282713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35340 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 424093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35344 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 636211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35346 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 565553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35350 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 282809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35356 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1909279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35358 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2262977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35362 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 848713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35364 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 424429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 212227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35374 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 283001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 424573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 424597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35386 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 283097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35388 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 637003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35392 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1274149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35394 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 849481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35398 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 283193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35400 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 566417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35404 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 424861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 70823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35412 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35416 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 850009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35418 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 141677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 35420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 35422 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1133537)⟩
end Erdos203Work.SmallBound
