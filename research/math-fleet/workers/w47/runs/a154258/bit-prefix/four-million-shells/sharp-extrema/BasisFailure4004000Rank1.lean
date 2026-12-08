import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SharpPrimeBudgets.BasisFailure4004000Rank1
private def divisor : ℕ → ℕ
  | 58 => 5
  | 59 => 3
  | 100 => 31
  | 101 => 503
  | 121 => 3
  | 122 => 13
  | 163 => 19
  | 164 => 3
  | 184 => 5
  | 185 => 5
  | 226 => 17
  | 227 => 3
  | 247 => 3
  | 248 => 17
  | 289 => 3
  | 290 => 103
  | 310 => 3
  | 311 => 41
  | 352 => 41
  | 353 => 23
  | 373 => 107
  | 374 => 3
  | 415 => 3
  | 416 => 5
  | 436 => 73
  | 437 => 11
  | 476 => 5
  | 478 => 3
  | 479 => 5
  | 497 => 3
  | 499 => 37
  | 500 => 3
  | 539 => 3
  | 541 => 17
  | 542 => 3
  | 559 => 3
  | 560 => 3
  | 562 => 43
  | 563 => 3
  | 590 => 7
  | 592 => 5
  | 593 => 823
  | 595 => 5
  | 596 => 37
  | 598 => 7
  | 599 => 23
  | 601 => 5
  | 602 => 5
  | 604 => 5
  | 605 => 5
  | 611 => 5
  | 613 => 3
  | 614 => 11
  | 616 => 41
  | 617 => 3
  | 619 => 89
  | 620 => 5
  | 622 => 41
  | 623 => 17
  | 625 => 3
  | 626 => 19
  | 653 => 3
  | 655 => 19
  | 656 => 3
  | 658 => 3
  | 659 => 5
  | 661 => 3
  | 662 => 3
  | 664 => 3
  | 665 => 3
  | 667 => 83
  | 668 => 3
  | 674 => 5
  | 676 => 1249
  | 677 => 11
  | 679 => 19
  | 680 => 5
  | 682 => 743
  | 683 => 5
  | 685 => 17
  | 686 => 83
  | 688 => 23
  | _ => 1

private def data : Case := ⟨4155485,4004000,[],divisor⟩
private theorem checked : Checked data := by decide +kernel
theorem only_these {p : ℕ} (hp : RepresentsWith 4155485 p) (hb : p≤4004000) :
    p ∈ [] := complete (c:=data) checked (by decide +kernel) hp hb

theorem failure : ¬ (∃ p : ℕ, RepresentsWith 4155485 p ∧ p≤4004000) := by
  rintro ⟨p,hp,bp⟩
  have mp := only_these hp bp
  exact List.not_mem_nil mp

#print axioms failure
end A154258.SharpPrimeBudgets.BasisFailure4004000Rank1
