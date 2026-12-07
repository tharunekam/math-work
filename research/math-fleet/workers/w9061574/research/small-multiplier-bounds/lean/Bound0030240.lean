import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0030240 (j : Fin 96) (h : (30240+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30240+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 30240 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2177353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30244 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 362941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30246 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 483953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30250 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 242009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30256 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 242057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30258 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1452433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30264 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30270 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 544879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30274 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 242201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30276 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1634959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 363373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30282 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 363397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30286 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1090333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 181759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30298 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 242393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30300 6) h)
  · exact ⟨4,4,(by norm_num1 : Nat.Prime 39270097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 121229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 363757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 181903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 363829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30324 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 363901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 60659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30330 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 545959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 30332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 30334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 182011)⟩
end Erdos203Work.SmallBound
