import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0053376 (j : Fin 96) (h : (53376+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(53376+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 53376 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 854033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53380 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2562289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 213533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53386 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 25946083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 213557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53394 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 640741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53398 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 961183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53400 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 854417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53406 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3418049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 640957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53416 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 961507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53418 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2884627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53422 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53424 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 641101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53430 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 854897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53436 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 854993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53446 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1924093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53448 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7696657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53454 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 213821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53458 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1283017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53464 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 320791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53466 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5132833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53470 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1924957)⟩
end Erdos203Work.SmallBound
