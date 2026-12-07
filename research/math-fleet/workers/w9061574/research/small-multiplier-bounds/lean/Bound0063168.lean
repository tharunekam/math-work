import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0063168 (j : Fin 96) (h : (63168+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(63168+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 63168 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 758029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 379039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63174 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 758101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63178 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 379087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63184 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 505481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 379123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 379147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63192 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1516633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63196 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1137547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63198 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 24268417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63202 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2022497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63204 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1011281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63208 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3034033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63210 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1011377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63214 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1517161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 252869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63220 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63222 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 252893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63226 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1517449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63228 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4046657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63232 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 379399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63234 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4047041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63238 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4553209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 758893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63246 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 20492029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63250 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1138519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63252 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63256 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6072673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63258 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3036433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 379579)⟩
end Erdos203Work.SmallBound
