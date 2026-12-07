import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055296 (j : Fin 96) (h : (55296+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55296+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55296 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 995347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55308 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 663709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55312 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5310049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55314 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55318 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2655313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55320 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 663853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55324 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55326 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 885233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 663973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 331999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55336 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 996067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55338 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 996103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55342 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 664117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55344 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 664141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55348 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1771169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55350 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1992637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55356 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 885713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55360 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2657329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 332203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55372 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1328953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 332251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 664549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 332287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55386 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 221549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55390 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 443129)⟩
end Erdos203Work.SmallBound
