import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0015168 (j : Fin 96) (h : (15168+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15168+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 15168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 182029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15174 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 182101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15178 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 485729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15180 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1093033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15184 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 546661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15186 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 273367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15190 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1093753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 91183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 182389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15202 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 364873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 182509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15210 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 2464183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15214 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 182653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15222 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 974273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15226 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 822259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 60917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 91411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15238 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 487649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 182893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 30491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15246 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 243953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15250 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 549037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15252 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 183037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15256 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 274627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15258 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 366217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 15260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 15262 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 366313)⟩
end Erdos203Work.SmallBound
