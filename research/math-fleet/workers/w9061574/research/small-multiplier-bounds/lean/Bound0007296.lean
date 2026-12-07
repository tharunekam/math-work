import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007296 (j : Fin 96) (h : (7296+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7296+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 87613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7302 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 116849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7306 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 350737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7308 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 526249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7320 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 87853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 43987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 176089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 88069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 44059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7344 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 44071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7348 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7350 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 117617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 44131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7356 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7360 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 44203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7368 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 176857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7372 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7374 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 29501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7378 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7380 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 132859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7384 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7386 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 132967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7390 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14783)⟩
end Erdos203Work.SmallBound
