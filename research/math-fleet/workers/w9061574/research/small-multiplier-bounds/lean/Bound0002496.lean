import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0002496 (j : Fin 96) (h : (2496+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(2496+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 2496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 14983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2500 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2502 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 405487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2506 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 45127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2508 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2512 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 90469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2518 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2520 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 30253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2526 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 40433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2530 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 15187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2532 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2536 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 20297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2538 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 30469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2544 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2548 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 15307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2554 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 15331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 46027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2560 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 46099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2562 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2566 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 61609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 30829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2572 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 10301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2578 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 30949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2580 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 185833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2584 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 5171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2586 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 46567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2590 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 46639)⟩
end Erdos203Work.SmallBound
