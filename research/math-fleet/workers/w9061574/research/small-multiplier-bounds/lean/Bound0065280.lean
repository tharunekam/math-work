import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0065280 (j : Fin 96) (h : (65280+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(65280+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 65280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 783373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 391711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65286 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1566889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65290 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4700953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65292 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1044689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65296 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 18805537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65298 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3134353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65302 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2089697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65304 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 783661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65310 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 783733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65314 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 391903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 391939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65326 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1175887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65328 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3527767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 391999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65338 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2090849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65340 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6272737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65344 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 522761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65346 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 261389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65350 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 784213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65352 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3529063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 784309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65362 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2353069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65364 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1045841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65368 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2091809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65370 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7060069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392251)⟩
end Erdos203Work.SmallBound
