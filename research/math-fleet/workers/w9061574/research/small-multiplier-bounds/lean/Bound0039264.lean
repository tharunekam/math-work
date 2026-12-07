import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0039264 (j : Fin 96) (h : (39264+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39264+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 39264 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 471253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39274 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 471301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39280 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1256993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 235723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39288 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2121607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39292 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1414549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 471589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39300 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1414837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39304 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 314441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39316 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1887217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39318 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39322 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1258337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 235951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 471949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39330 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3775777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39334 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 708031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 157349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39340 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 708139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39342 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 944233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39346 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 314777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39348 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 472189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39352 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 78707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39354 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 472261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 472309)⟩
end Erdos203Work.SmallBound
