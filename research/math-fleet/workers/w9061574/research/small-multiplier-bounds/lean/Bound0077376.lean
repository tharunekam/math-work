import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0077376 (j : Fin 96) (h : (77376+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(77376+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 77376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77380 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 12535723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 928597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77386 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16715593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77388 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1393003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77394 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 928813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77404 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9907841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 309629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77416 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2787013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77418 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 309677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77424 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1238801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77428 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1393723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77436 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7433953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77440 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77442 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1239089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77446 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1394047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77448 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 309797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77452 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1858873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77454 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1239281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77458 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5577049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77464 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 929581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77470 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154943)⟩
end Erdos203Work.SmallBound
