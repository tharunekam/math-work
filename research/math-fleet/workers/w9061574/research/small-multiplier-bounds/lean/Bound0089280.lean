import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0089280 (j : Fin 96) (h : (89280+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89280+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 89280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1071373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89286 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1428593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89290 6) h)
  · exact ⟨9,1,(by norm_num1 : Nat.Prime 137150977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89292 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1428689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89296 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 535783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89298 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 357197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89302 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2857697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89304 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1071661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89308 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1607563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89310 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3215197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89314 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 714521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89316 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5716289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89322 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 357293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89326 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8575393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89328 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1607923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 535999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89334 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2144041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89338 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2144137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89340 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3216277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 178691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89346 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 357389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89350 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 714809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89352 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5718593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89356 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3216853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 357437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89362 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2144713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89364 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1072429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 536227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89374 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1608751)⟩
end Erdos203Work.SmallBound
