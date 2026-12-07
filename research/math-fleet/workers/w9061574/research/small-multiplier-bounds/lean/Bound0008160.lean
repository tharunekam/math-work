import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0008160 (j : Fin 96) (h : (8160+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(8160+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 8160 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 1762777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 48991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8170 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 294157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8176 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 883117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8182 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 785569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8184 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 98221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 98269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8190 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 589753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8202 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 131249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8206 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 65657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8208 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 525377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8212 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8214 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 131441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8218 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 197257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8220 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 1775737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8224 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 98773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8236 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 197689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8238 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 32957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 16487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8244 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 148411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8248 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 65993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8250 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 99013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 49531)⟩
end Erdos203Work.SmallBound
