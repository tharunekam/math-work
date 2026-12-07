import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0097344 (j : Fin 96) (h : (97344+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(97344+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 97344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 389381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97348 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 778793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97350 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1752319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97354 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1168261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97356 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2336569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97360 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97362 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1168357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 584203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97368 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1752643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97372 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1168477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97374 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1168501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97378 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1752823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97380 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4674289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97386 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3505933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 584347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 584359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97396 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10518877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1168789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97402 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5259763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 389621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97408 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1168933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97414 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1753471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97416 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1558673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97420 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1753579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97422 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2338153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97426 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 28058977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1169149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 194867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97434 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1753831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 97436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 97438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1169269)⟩
end Erdos203Work.SmallBound
