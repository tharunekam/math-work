import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0013152 (j : Fin 96) (h : (13152+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(13152+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 13152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13156 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 631537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13158 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 947449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 78979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13164 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 315961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13168 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13170 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 632209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13174 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 105401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 52709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13182 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 52733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13186 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 632977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 52757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 158341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13198 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13200 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 211217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13206 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 211313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13216 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 317209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13218 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 317257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13222 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 317353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 52901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 26459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13230 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 238159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 79423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13240 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 105929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13242 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 52973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13246 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 105977)⟩
end Erdos203Work.SmallBound
