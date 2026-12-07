import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096288 (j : Fin 96) (h : (96288+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96288+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96288 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13865617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96294 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1733311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96298 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1733383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96306 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1733527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96316 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 770537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1155829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 577939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96324 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1155901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96328 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4623793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96330 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1541297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96334 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3082721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96336 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1734067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96342 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3468349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96346 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1734247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 385397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96352 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3468709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96358 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 770873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 578203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96370 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 385493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96376 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1734787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96378 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5204467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96382 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 192767)⟩
end Erdos203Work.SmallBound
