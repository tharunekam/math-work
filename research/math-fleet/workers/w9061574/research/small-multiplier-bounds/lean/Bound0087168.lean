import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0087168 (j : Fin 96) (h : (87168+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(87168+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 87168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1046029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87174 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9414901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87178 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2789729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87180 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1569259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87184 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 697481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87186 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1394993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87190 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2790113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87192 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4708423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87196 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 18834553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87198 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1046389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87202 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87204 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 22324481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87208 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 697673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87210 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3139597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87214 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87216 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3139813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87220 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87222 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1046677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87226 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1570087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87228 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87234 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 16749121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87238 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 697913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87240 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1570339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87246 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 348989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87250 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1570519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87252 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 523519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 523543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87258 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1570663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 174527)⟩
end Erdos203Work.SmallBound
