import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0032160 (j : Fin 96) (h : (32160+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(32160+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 32160 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3087457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 192991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32166 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 579079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32176 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1737559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32182 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 772393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32184 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 579331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32188 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 772537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 193147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32194 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 257561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 193183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32202 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32206 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 193243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32208 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32212 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1030817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32214 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 193327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32224 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32226 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1740259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 193387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32232 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2062913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 193423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32238 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 580303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32242 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1160749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 128981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32248 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 193507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32254 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2322361)⟩
end Erdos203Work.SmallBound
