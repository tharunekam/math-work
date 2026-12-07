import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0085248 (j : Fin 96) (h : (85248+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(85248+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 85248 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1534483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85252 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85254 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1534591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85258 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2728289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85260 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1023133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85272 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1023277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85276 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9209917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85278 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4605067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85282 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12280753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 341141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85290 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13817143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85294 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 682361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85296 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4094257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85302 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4606363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85308 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1535563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 170627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85318 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4607227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85320 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1365137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85324 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3071701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 511963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1023973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85332 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 341333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85336 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 682697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 341357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 512059)⟩
end Erdos203Work.SmallBound
