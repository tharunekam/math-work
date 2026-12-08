import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SharpPrimeBudgets.BasisFailure2000000Rank1
private def divisor : ℕ → ℕ
  | 56 => 3
  | 58 => 61
  | 98 => 17
  | 100 => 19
  | 119 => 7
  | 121 => 3
  | 161 => 3
  | 163 => 7
  | 182 => 29
  | 184 => 191
  | 224 => 3
  | 226 => 7
  | 245 => 7
  | 247 => 3
  | 287 => 1049
  | 289 => 3
  | 308 => 5
  | 310 => 3
  | 350 => 5
  | 352 => 5
  | 371 => 3
  | 373 => 5
  | 413 => 1321
  | 415 => 3
  | 434 => 11
  | 436 => 11
  | 475 => 37
  | 476 => 29
  | 478 => 3
  | 496 => 3
  | 497 => 3
  | 499 => 5
  | 527 => 3
  | 529 => 37
  | 530 => 3
  | 532 => 3
  | 533 => 5
  | 535 => 3
  | 536 => 3
  | 538 => 3
  | 539 => 3
  | 541 => 7
  | 548 => 3
  | 550 => 113
  | 551 => 3
  | 553 => 3
  | 554 => 7
  | 556 => 3
  | 557 => 3
  | 559 => 3
  | 560 => 3
  | 562 => 7
  | 590 => 31
  | 592 => 7
  | 593 => 5
  | 595 => 17
  | 596 => 17
  | 598 => 5
  | 599 => 17
  | 601 => 19
  | 602 => 41
  | 604 => 61
  | 611 => 61
  | 613 => 3
  | 614 => 7
  | 616 => 17
  | 617 => 3
  | 619 => 17
  | 620 => 7
  | 622 => 7
  | 623 => 71
  | 625 => 3
  | 653 => 3
  | 655 => 41
  | 656 => 3
  | 658 => 3
  | 659 => 569
  | 661 => 3
  | 662 => 3
  | 664 => 3
  | 665 => 3
  | _ => 1

private def data : Case := ⟨2063081,2000000,[],divisor⟩
private theorem checked : Checked data := by decide +kernel
theorem only_these {p : ℕ} (hp : RepresentsWith 2063081 p) (hb : p≤2000000) :
    p ∈ [] := complete (c:=data) checked (by decide +kernel) hp hb

theorem failure : ¬ (∃ p : ℕ, RepresentsWith 2063081 p ∧ p≤2000000) := by
  rintro ⟨p,hp,bp⟩
  have mp := only_these hp bp
  exact List.not_mem_nil mp

#print axioms failure
end A154258.SharpPrimeBudgets.BasisFailure2000000Rank1
