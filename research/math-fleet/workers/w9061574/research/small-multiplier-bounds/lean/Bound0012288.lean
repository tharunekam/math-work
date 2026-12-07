import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012288 (j : Fin 96) (h : (12288+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12288+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 49157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12292 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 147517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 73771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12298 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 885529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 147613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12306 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 664579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 49253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12316 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 221707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12318 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 49277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 73939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 73951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12330 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 197297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12336 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 222067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12340 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12342 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 444349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12346 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 222247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12348 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 296377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12352 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 296473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12358 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 98873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12364 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 148381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 74203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12370 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 222679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12372 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 197969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12376 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 99017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12378 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 148549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12382 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 24767)⟩
end Erdos203Work.SmallBound
