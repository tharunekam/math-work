import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028320 (j : Fin 96) (h : (28320+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28320+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28320 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 453137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 169951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28326 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1529659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28332 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 453329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28336 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 226697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28348 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 680377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28350 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 453617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28356 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 680569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 170167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28366 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 226937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 340429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28374 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28378 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 510823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28380 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 340573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28384 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 227081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28386 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1532899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28390 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28392 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 4088593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28396 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 170383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 340789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28402 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28408 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 340909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 340933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28414 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 909281)⟩
end Erdos203Work.SmallBound
