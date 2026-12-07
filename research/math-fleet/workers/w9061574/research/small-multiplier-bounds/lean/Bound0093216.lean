import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093216 (j : Fin 96) (h : (93216+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93216+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93216 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3355813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1118653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93222 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5966273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93226 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 745817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93232 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1118797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93234 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93238 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1118893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93244 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1118941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 559483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93250 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3357037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93252 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1119037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93256 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1678627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93258 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1119109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93262 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2984417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 559591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93268 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 746153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93270 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1678879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93274 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93276 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5036959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 559687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93282 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1119397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93286 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 45337483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 373157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 373181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1119589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 559807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 559831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 373229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93310 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1119733)⟩
end Erdos203Work.SmallBound
