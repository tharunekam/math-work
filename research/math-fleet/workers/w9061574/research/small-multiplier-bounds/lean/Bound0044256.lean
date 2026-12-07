import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0044256 (j : Fin 96) (h : (44256+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(44256+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 44256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44260 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44266 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1062409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 531229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44272 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44274 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 177101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44278 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1062697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44280 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 708497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44286 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 708593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44292 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 177173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44296 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 354377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 531589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44308 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3190249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44310 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1595197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 265891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 177269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44322 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 531877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44326 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 797887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44328 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1063897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 88667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44334 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1596061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 532069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44344 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 532141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44346 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 266083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 44348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 44350 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 798319)⟩
end Erdos203Work.SmallBound
