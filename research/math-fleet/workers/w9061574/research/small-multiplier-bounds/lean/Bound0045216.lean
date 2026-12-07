import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045216 (j : Fin 96) (h : (45216+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45216+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45216 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 723473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45220 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 361769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45222 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1085353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45228 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2442367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45232 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 542797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45234 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 542821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1085737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45240 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 723857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45250 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 13032289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45252 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1086073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45256 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1629253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45258 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2172433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45264 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 181061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45268 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2444527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 543253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45274 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45276 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 724433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45280 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1630117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45282 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2445283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 181157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45292 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1630549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45298 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45304 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 543661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45306 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 815527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 271867)⟩
end Erdos203Work.SmallBound
