import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0078240 (j : Fin 96) (h : (78240+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(78240+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 78240 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1251857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78246 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 312989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78250 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 626009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78252 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1252049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 469543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78262 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 939157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78264 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 939181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78268 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 469627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78274 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 626201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 469687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 469723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78288 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 939469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78292 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16911289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78294 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1252721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78298 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 626393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78300 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 939613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78304 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 939661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78306 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1252913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 469879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78316 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2819413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78318 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5012417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 469939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 313301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 939973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 156671)⟩
end Erdos203Work.SmallBound
