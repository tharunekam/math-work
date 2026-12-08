import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SharpPrimeBudgets.BasisFailure4004000Rank2
private def divisor : ℕ → ℕ
  | 57 => 103
  | 77 => 3
  | 79 => 19
  | 80 => 3
  | 99 => 5
  | 120 => 3
  | 140 => 3
  | 142 => 7
  | 143 => 3
  | 162 => 5
  | 183 => 7
  | 203 => 5
  | 205 => 5
  | 206 => 5
  | 225 => 113
  | 246 => 3
  | 266 => 5
  | 268 => 3
  | 269 => 5
  | 288 => 3
  | 309 => 3
  | 329 => 61
  | 331 => 7
  | 332 => 19
  | 351 => 7
  | 372 => 1069
  | 392 => 5
  | 394 => 5
  | 395 => 5
  | 414 => 3
  | 435 => 13
  | 455 => 3
  | 457 => 19
  | 458 => 3
  | 477 => 3
  | 498 => 13
  | 518 => 7
  | 520 => 3
  | 521 => 7
  | 537 => 7
  | 540 => 47
  | 549 => 541
  | 552 => 43
  | 555 => 1759
  | 558 => 7
  | 561 => 5
  | 569 => 3
  | 571 => 47
  | 572 => 3
  | 574 => 3
  | 575 => 31
  | 577 => 3
  | 578 => 3
  | 580 => 3
  | 581 => 3
  | 583 => 17
  | 584 => 3
  | 591 => 7
  | 594 => 47
  | 597 => 379
  | 600 => 3
  | 603 => 11
  | 612 => 3
  | 615 => 3
  | 618 => 3
  | 621 => 11
  | 624 => 3
  | 632 => 3
  | 634 => 7
  | 635 => 3
  | 637 => 3
  | 638 => 751
  | 640 => 3
  | 641 => 3
  | 643 => 3
  | 644 => 3
  | 646 => 61
  | 647 => 3
  | 654 => 5
  | 657 => 5
  | 660 => 11
  | 663 => 11
  | 666 => 61
  | 675 => 5
  | 678 => 5
  | 681 => 7
  | 684 => 3
  | 687 => 7
  | 695 => 13
  | 697 => 251
  | 698 => 5
  | 700 => 17
  | 701 => 7
  | 703 => 5
  | 704 => 17
  | 706 => 13
  | 707 => 313
  | _ => 1

private def data : Case := ⟨4082058,4004000,[3981401],divisor⟩
private theorem checked : Checked data := by decide +kernel
theorem only_these {p : ℕ} (hp : RepresentsWith 4082058 p) (hb : p≤4004000) :
    p ∈ [3981401] := complete (c:=data) checked (by decide +kernel) hp hb

theorem failure : ¬ (∃ p q : ℕ, p≠q ∧ RepresentsWith 4082058 p ∧ p≤4004000 ∧ RepresentsWith 4082058 q ∧ q≤4004000) := by
  rintro ⟨p,q,pq,hp,bp,hq,bq⟩
  have mp := only_these hp bp
  have mq := only_these hq bq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq
  omega

#print axioms failure
end A154258.SharpPrimeBudgets.BasisFailure4004000Rank2
