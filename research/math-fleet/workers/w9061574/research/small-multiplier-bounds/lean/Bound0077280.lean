import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0077280 (j : Fin 96) (h : (77280+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(77280+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 77280 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 927373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77286 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1854889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77292 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 309173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77296 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 618377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77298 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8348293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77302 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2473697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 309269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77322 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 309293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 463963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77328 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 309317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77338 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1392103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77344 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77346 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11137969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77350 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5569273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 309437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 154727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77364 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 309461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 928429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 928453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 77372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 77374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 464251)⟩
end Erdos203Work.SmallBound
