import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0025248 (j : Fin 96) (h : (25248+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(25248+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 25248 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 302989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25252 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 808097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25258 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1212433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25260 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 404177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25264 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 202121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 151603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25272 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 909829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25276 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 606649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25282 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 3640753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25288 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 303469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 303493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 151783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25300 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 202409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25302 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 404849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25306 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 455527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25308 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 607417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25314 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 303781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25318 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 810209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25320 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2430817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25324 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 50651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25326 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 911773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25330 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 911917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 101333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25336 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 608089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25338 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 304069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 25340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 25342 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 912349)⟩
end Erdos203Work.SmallBound
