import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0087264 (j : Fin 96) (h : (87264+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(87264+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 87264 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1570771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1047229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87270 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1570879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87274 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1570951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 349109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87280 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 698249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 349133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87286 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 698297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87288 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1047469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 523759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 523771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87298 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87300 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1396817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87304 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3142981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87306 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3143053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 523867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87312 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4714903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 523903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87318 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1571743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87322 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 50298049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87324 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4715551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 523987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87334 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4716091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2096089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 349373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87346 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1572247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87348 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 349397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 524119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87354 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1048261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1048309)⟩
end Erdos203Work.SmallBound
