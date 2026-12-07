import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0080160 (j : Fin 96) (h : (80160+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(80160+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 80160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 480967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80164 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 961981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80166 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 320669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 320693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80176 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3848497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80178 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1443223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80182 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80184 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 320741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80188 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 641513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80190 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 481147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 481171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80196 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7698913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80202 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5132993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80206 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1443727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 962509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80212 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2887669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80214 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 320861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80218 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1925257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 962653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80224 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4332151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 481363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 481387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80232 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4332583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80236 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 641897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80238 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 962869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80242 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2888749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80244 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1444411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80248 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 160499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80250 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3852049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 481531)⟩
end Erdos203Work.SmallBound
