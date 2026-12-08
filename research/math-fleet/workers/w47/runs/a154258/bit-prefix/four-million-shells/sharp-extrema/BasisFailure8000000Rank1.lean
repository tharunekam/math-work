import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SharpPrimeBudgets.BasisFailure8000000Rank1
private def divisor : ℕ → ℕ
  | 58 => 5
  | 59 => 3
  | 100 => 13
  | 101 => 1741
  | 121 => 3
  | 122 => 11
  | 163 => 19
  | 164 => 3
  | 184 => 5
  | 185 => 5
  | 226 => 11
  | 227 => 3
  | 247 => 3
  | 248 => 19
  | 289 => 3
  | 290 => 1613
  | 310 => 3
  | 311 => 13
  | 352 => 2351
  | 353 => 7
  | 373 => 7
  | 374 => 3
  | 415 => 3
  | 416 => 5
  | 436 => 11
  | 437 => 29
  | 478 => 3
  | 479 => 5
  | 499 => 193
  | 500 => 3
  | 539 => 3
  | 541 => 19
  | 542 => 3
  | 560 => 3
  | 562 => 2447
  | 563 => 3
  | 590 => 1117
  | 592 => 5
  | 593 => 7
  | 595 => 5
  | 596 => 17
  | 598 => 17
  | 599 => 7
  | 601 => 5
  | 602 => 5
  | 604 => 5
  | 605 => 5
  | 611 => 5
  | 613 => 3
  | 614 => 163
  | 616 => 17
  | 617 => 3
  | 619 => 17
  | 620 => 5
  | 622 => 89
  | 623 => 101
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
  | 667 => 7
  | 668 => 3
  | 674 => 5
  | 676 => 29
  | 677 => 37
  | 679 => 7
  | 680 => 5
  | 682 => 7
  | 683 => 5
  | 685 => 13
  | 686 => 7
  | 688 => 13
  | 689 => 7
  | 716 => 3
  | 718 => 13
  | 719 => 3
  | 721 => 3
  | 722 => 7
  | 724 => 3
  | 725 => 3
  | 727 => 3
  | 728 => 3
  | 730 => 7
  | _ => 1

private def data : Case := ⟨8213885,8000000,[],divisor⟩
private theorem checked : Checked data := by decide +kernel
theorem only_these {p : ℕ} (hp : RepresentsWith 8213885 p) (hb : p≤8000000) :
    p ∈ [] := complete (c:=data) checked (by decide +kernel) hp hb

theorem failure : ¬ (∃ p : ℕ, RepresentsWith 8213885 p ∧ p≤8000000) := by
  rintro ⟨p,hp,bp⟩
  have mp := only_these hp bp
  exact List.not_mem_nil mp

#print axioms failure
end A154258.SharpPrimeBudgets.BasisFailure8000000Rank1
