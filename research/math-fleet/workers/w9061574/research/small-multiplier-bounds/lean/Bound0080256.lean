import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0080256 (j : Fin 96) (h : (80256+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(80256+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 80256 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3852337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80260 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7705057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80262 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 321053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80266 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8668837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 321077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80272 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 481639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80274 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 481651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80278 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 642233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80280 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2890117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80284 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 642281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80286 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8670997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80290 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80292 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1927033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80296 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1927129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80298 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4336147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80302 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7709089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80304 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 321221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 481867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80314 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1445671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80316 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1445707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80320 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3855409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 481939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 481963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80328 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1927897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80332 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1927993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80334 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 321341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80338 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2570849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80340 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2892277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80344 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 482071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80346 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1285553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80350 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 642809)⟩
end Erdos203Work.SmallBound
