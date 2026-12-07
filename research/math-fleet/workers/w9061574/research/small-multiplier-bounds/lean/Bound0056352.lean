import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0056352 (j : Fin 96) (h : (56352+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(56352+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 56352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56356 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2705137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56358 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3043387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56362 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3043603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56364 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56368 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4058569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56370 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 901937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 676597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56388 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2706673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56398 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56410 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5415457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56412 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8123473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56416 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 451337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56418 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 677029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56422 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 677077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56424 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2031301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56430 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2708689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56434 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 451481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 225749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56440 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1806113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 338683)⟩
end Erdos203Work.SmallBound
