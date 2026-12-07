import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0092160 (j : Fin 96) (h : (92160+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92160+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 92160 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4423729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 552991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92166 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2212009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92170 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3318157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92172 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1474769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92176 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1659187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 368717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92184 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1474961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92188 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2212537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92190 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1106293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 368789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92202 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6638617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92206 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 737657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1106509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92214 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3319741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92218 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 737753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1106653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92230 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92232 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1475729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92236 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 737897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92238 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 368957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92248 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2213977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 553507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 92252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 92254 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 184511)⟩
end Erdos203Work.SmallBound
