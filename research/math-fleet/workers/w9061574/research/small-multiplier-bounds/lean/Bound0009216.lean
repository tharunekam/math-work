import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009216 (j : Fin 96) (h : (9216+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9216+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9216 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 221209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9220 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9226 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 498259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 110749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9238 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 166303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9240 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 998029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9244 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 73961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9246 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 2663137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9256 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 166627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9258 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 111109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9264 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 111253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9274 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 74201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 111373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9282 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 222793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9286 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 74297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9288 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1337617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 37181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9298 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 446353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9304 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 74441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 55843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9310 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 74489)⟩
end Erdos203Work.SmallBound
