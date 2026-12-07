import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0058272 (j : Fin 96) (h : (58272+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58272+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 58272 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2097829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58282 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1865057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58288 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58290 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 699493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58294 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 699541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58296 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1399129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58300 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 466409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58306 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1049527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58308 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 699709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 699757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58314 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2099341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58322 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58323 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58324 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5599201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58328 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58329 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58330 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58332 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 933329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58334 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58335 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58336 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7467137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58338 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58340 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58341 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58342 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58344 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2800561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58348 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 50413537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 350107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58354 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1050391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58356 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2801137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58360 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1867553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 350179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58366 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1400809)⟩
end Erdos203Work.SmallBound
