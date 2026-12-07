import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060288 (j : Fin 96) (h : (60288+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60288+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60288 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3858497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60294 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 964721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60298 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 482393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60304 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 482441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 361903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 723829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60324 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 723901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60328 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 482633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 723973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60336 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 34754113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60340 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 724093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60346 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1086247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60348 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 17380513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60352 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1931297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60354 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60358 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 482873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60360 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 965777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 362191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60366 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 724453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60372 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 965969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60376 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 483017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 241517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60382 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 120767)⟩
end Erdos203Work.SmallBound
