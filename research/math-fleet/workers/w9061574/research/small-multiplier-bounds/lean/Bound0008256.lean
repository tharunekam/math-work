import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0008256 (j : Fin 96) (h : (8256+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(8256+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 8256 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8260 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 66089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8262 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8268 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1190737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8272 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8274 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 595801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8278 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 99349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8280 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 149059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8286 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8292 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 132689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8298 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 398353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8302 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8310 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 99733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8314 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8316 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 133073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8320 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8326 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 66617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8328 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 33317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8334 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 200041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8338 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 66713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 50047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8346 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 150247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8350 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16703)⟩
end Erdos203Work.SmallBound
