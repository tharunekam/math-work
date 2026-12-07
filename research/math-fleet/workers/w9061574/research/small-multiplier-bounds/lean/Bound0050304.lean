import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050304 (j : Fin 96) (h : (50304+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50304+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50308 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1207417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50314 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 603781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50316 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 805073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50322 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7246513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50326 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7247089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 603949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50334 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1812061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 604069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50340 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2416369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50344 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 402761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50346 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50350 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 302143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50362 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4834849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 302191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50368 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1611809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 302227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50374 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 403001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50376 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 806033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 302287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 302299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50386 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 403097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100799)⟩
end Erdos203Work.SmallBound
