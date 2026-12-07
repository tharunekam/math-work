import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062304 (j : Fin 96) (h : (62304+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62304+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62304 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 996881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62308 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2990833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62310 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1121599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62314 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 498521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62322 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3365443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62328 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 249317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 373999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 249341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62338 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 374047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62344 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 498761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 374083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62350 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62352 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 997649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62356 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 498857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 249437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62362 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3367603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62364 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1122571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62368 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 748453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62374 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2245501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62376 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1497049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 374287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 249533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62386 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1497289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62388 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 748669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62392 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 374359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62394 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2994961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124799)⟩
end Erdos203Work.SmallBound
