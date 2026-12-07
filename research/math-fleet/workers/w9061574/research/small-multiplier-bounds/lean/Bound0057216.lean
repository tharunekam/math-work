import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057216 (j : Fin 96) (h : (57216+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57216+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57222 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5493409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57226 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 457817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57228 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1373497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57238 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 686893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57244 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1030411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57246 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 228989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57250 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 458009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57252 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 916049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57268 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4123369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57274 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1030951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57276 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1030987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57286 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2749777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57292 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 687517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 229181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57298 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 114599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57300 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4125673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 343831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57306 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 916913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57310 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 12379177)⟩
end Erdos203Work.SmallBound
