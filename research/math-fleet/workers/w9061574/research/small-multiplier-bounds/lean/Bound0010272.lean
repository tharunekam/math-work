import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0010272 (j : Fin 96) (h : (10272+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(10272+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 10272 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 369829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10276 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 82217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10282 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 123397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10288 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 246937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 123493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10294 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 82361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10300 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 370837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10302 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 61843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10308 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 556687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10314 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 165041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 61927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10324 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 82601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10326 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 165233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 20663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 248089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10342 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1489393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10348 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 82793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10350 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 124213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 62143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10360 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 82889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 41453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 10364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 10366 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 373213)⟩
end Erdos203Work.SmallBound
