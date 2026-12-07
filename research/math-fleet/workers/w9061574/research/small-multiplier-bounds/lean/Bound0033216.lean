import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033216 (j : Fin 96) (h : (33216+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33216+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33216 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1793719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33220 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 14351473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 132893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33226 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1594897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33228 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 598123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 199411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33238 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 598303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 199447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33246 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 132989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33250 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 266009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33256 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 4256897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33258 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1596433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33262 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3193249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33264 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 399181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33268 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 266153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33270 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3194017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33274 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1064801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 199687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33282 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 532529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33286 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 266297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 133157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33294 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 399541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33298 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 599383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 199807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 199831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33306 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 799369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33310 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 266489)⟩
end Erdos203Work.SmallBound
