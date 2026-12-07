import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002400 (j : Fin 96) (h : (2400+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2400+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2410 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 19289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2418 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2422 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 29077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2428 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 19433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2430 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 29173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2440 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 87877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2442 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 39089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2448 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 29389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2452 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 29437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2464 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2466 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 59209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2470 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2472 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 39569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2476 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 44587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2478 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 44623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2482 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2484 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 9941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2488 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 19913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2494 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 19961)⟩
end Erdos203Work.SmallBound
