import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0042240 (j : Fin 96) (h : (42240+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(42240+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 42240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 253447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42244 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 506941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42246 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 760447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42252 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2281663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 253543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42258 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 507109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42262 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3042937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42264 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 676241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42268 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 338153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42270 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 676337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42274 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42276 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1014649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42280 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1352993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42282 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4059169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42286 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 338297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42288 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 761203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42292 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1353377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42294 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 169181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 507589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42300 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1522837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42304 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1522981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42306 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1015369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 253867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 253879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42316 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2031217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42318 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2708417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42322 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1015753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 253951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42328 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 84659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 253987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42334 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 508021)⟩
end Erdos203Work.SmallBound
