import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0087360 (j : Fin 96) (h : (87360+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(87360+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 87360 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 56609929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87364 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2096761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87370 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1572679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 349493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87376 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3145573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1048549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87382 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87384 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1398161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87388 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 699113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87394 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1573111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 349589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87400 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4195249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87402 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1048837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87406 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2097769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87408 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 349637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87412 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2797217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87414 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4195921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87418 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1573543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87420 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1398737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87426 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 349709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87430 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 699449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87436 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 11191937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87438 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 84990709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87442 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2798177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87444 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1399121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87448 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2098777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87450 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524731)⟩
end Erdos203Work.SmallBound
