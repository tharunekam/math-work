import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0046176 (j : Fin 96) (h : (46176+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46176+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 46176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46182 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 184733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46186 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 831367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 554269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46194 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 739121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46198 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46200 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 739217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46204 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46206 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 184829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46210 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 831799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46216 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1663813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46218 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1109257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46222 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 554677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 184901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46230 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 832159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 184949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 554893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46242 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 8878657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 184997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 92507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46258 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 555109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 277567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46264 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 370121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 185069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46270 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 370169)⟩
end Erdos203Work.SmallBound
