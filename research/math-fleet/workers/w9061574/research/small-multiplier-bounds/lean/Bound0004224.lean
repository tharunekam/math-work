import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004224 (j : Fin 96) (h : (4224+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4224+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 16901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4228 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 76123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 50773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 25411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 25423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 25447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4242 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 101833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4246 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 101929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4248 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 50989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4252 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 1377973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4258 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 51109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4260 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 51133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4264 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 76771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 25603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4272 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4276 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 34217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4282 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 102793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4284 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 51421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4288 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 34313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 25747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 25771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 17189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 51613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4302 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 25819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4306 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 34457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4308 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 77563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4314 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 103561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 51829)⟩
end Erdos203Work.SmallBound
