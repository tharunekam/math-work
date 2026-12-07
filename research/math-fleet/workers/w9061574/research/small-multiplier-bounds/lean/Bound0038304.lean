import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0038304 (j : Fin 96) (h : (38304+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(38304+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 38304 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2068471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38308 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 306473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38310 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 612977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38314 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38316 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 153269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38320 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 689779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38326 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 229963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38328 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2453057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38334 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2070091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38338 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 76679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38340 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 230047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38344 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 920281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38346 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2454209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 230107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38352 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 920473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38356 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 230143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 153437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38362 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1381069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38364 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 613841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38368 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 306953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 230227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38374 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 921001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 153509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38380 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1228193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 153533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38386 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3685153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 153557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38392 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3685729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38394 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 614321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 38396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 38398 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 691183)⟩
end Erdos203Work.SmallBound
