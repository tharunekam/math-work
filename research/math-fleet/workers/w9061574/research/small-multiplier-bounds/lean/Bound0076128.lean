import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076128 (j : Fin 96) (h : (76128+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76128+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76132 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76138 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 609113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76140 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1218257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 456871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76146 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8223877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76150 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 609209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76152 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1218449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76156 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2741653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1827817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76162 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 456979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 456991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76168 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4113127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1371079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76174 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1371151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 457099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76186 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7313953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76188 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76192 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1828633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76194 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76198 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 609593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76200 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1371619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76204 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 609641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76206 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1219313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 457279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76216 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1829209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76218 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 914629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 457339)⟩
end Erdos203Work.SmallBound
