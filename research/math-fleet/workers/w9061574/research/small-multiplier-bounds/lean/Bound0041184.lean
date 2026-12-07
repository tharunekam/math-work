import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0041184 (j : Fin 96) (h : (41184+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(41184+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 41184 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 658961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 494269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41190 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6672943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 494341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41196 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 164789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41200 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 494413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41202 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1483309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41206 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 329657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41208 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 164837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 247279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41214 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 13353661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41218 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4451653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41220 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 11871649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41224 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 329801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 247363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41230 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41232 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 5937553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41236 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3958753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41238 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1979473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41242 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41244 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2227231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41248 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41250 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 742519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41254 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 247531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41256 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 990169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41260 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 495133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 247579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 247603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41268 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2641217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41272 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 495277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41274 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 247651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82559)⟩
end Erdos203Work.SmallBound
