import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028224 (j : Fin 96) (h : (28224+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28224+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 112901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28228 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2032489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 338773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28234 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1355281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28236 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 451793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28240 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 338893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28242 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1016749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 169483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 112997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28252 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 904097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28258 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 169567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28266 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 678409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28270 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28272 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28274 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28275 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28276 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 226217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28278 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28280 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28281 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28282 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2715169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28284 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1810241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28286 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28287 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28288 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 226313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28290 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 509239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28292 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28293 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28294 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28296 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28298 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28299 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28300 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 226409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28302 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 113213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28304 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28305 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28306 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 169843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28308 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 509563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28310 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28311 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28312 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2038537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 169891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28316 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28317 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28318 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 226553)⟩
end Erdos203Work.SmallBound
