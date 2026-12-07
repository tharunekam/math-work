import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076224 (j : Fin 96) (h : (76224+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76224+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76228 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76230 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2744317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76234 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 457411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76240 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 609929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 457459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76246 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4117339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76248 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4879937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76252 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10980433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76258 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76260 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2745397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 915253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76272 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76276 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 610217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76278 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 29291137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76282 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 457711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76288 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 29294977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76290 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1220657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76294 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9765761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76296 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1373347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76300 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 610409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76302 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1831273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76306 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 610457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76308 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 305237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 915757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76314 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4121011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76318 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152639)⟩
end Erdos203Work.SmallBound
