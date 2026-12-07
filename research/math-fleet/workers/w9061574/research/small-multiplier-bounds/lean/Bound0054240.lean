import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0054240 (j : Fin 96) (h : (54240+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(54240+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 54240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54244 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 976411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54246 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 976447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54250 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54252 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1953109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54258 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 651109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54262 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1302313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54264 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 651181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54268 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2604913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54270 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54274 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 434201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54276 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 17585749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54280 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 434249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54282 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 651397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54292 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54294 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1954621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54298 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2606353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54304 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1303321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54310 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 651733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54312 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 217253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54316 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2607217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54318 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7821937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54328 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 977923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54330 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 325987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54334 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 978031)⟩
end Erdos203Work.SmallBound
