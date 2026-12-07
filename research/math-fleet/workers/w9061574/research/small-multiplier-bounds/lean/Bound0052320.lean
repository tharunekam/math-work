import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052320 (j : Fin 96) (h : (52320+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52320+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52320 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5022817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52324 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52326 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1883773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52336 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1884133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52348 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 418793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52356 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1884853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52360 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52362 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 628357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52366 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 942607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52368 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52374 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1885501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52378 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52380 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 942859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52384 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1257241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52386 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52390 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5029537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52396 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1886293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52402 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1886509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 209621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52408 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 628909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 314467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52414 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104831)⟩
end Erdos203Work.SmallBound
