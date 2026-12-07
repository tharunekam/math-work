import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0099168 (j : Fin 96) (h : (99168+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(99168+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 99168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1190029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99174 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1785151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99178 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1190149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99184 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1785331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99190 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1785439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99198 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4761553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99202 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3174497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99204 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1785691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99208 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 793673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99220 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 793769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99228 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2381497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99232 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3572389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99238 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99240 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1786339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99246 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6351809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 198503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99256 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2382169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 397037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 595579)⟩
end Erdos203Work.SmallBound
