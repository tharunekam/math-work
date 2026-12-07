import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040224 (j : Fin 96) (h : (40224+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40224+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40224 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 965401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40228 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 321833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 482773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40234 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40236 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 724267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40240 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1931569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40242 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 482917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40246 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 724447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 160997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40252 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2173663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40254 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 483061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40258 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 322073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 241567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40264 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4348621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40266 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 241603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40270 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 322169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40272 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 161093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40276 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 241663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40278 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2577857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40282 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40284 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 161141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40288 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 966937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40290 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3867937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40294 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 241771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 241783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40300 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40302 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 6529087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40306 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1451053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40308 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 161237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40312 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 80627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40314 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 645041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 483829)⟩
end Erdos203Work.SmallBound
