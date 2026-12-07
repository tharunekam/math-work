import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081216 (j : Fin 96) (h : (81216+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81216+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 324869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81220 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 649769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 324893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 487363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81228 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 974749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81232 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7798369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81234 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 324941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1949737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 487447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 487471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81246 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1299953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 487507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81252 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1950073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81256 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1462627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81258 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3900433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81264 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 975181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81268 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1950457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81270 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7802017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81274 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 487651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81276 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1300433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81280 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81286 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1950889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81288 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4389607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81292 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2601377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81298 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1951177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81300 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8780509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162623)⟩
end Erdos203Work.SmallBound
