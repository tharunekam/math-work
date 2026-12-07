import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088320 (j : Fin 96) (h : (88320+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88320+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 529927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88324 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88326 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1413233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 529987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 353333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88336 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9540397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88338 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 16961089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88342 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8480929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88344 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1413521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88350 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4240849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88356 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 353429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88360 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2827553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 353453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 530203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88368 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1590643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88374 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 353501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88378 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2828129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1060573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1060621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88386 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2121289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88390 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14319343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 530359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88396 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 707177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88398 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 16972609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88402 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 353621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88410 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1414577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88414 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 707321)⟩
end Erdos203Work.SmallBound
