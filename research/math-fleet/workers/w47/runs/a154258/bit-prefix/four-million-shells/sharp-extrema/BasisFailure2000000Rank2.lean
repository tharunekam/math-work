import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SharpPrimeBudgets.BasisFailure2000000Rank2
private def divisor : ℕ → ℕ
  | 56 => 3
  | 58 => 5
  | 98 => 37
  | 100 => 7
  | 119 => 181
  | 121 => 3
  | 161 => 3
  | 163 => 239
  | 182 => 5
  | 184 => 5
  | 224 => 3
  | 226 => 17
  | 245 => 11
  | 247 => 3
  | 287 => 7
  | 289 => 3
  | 308 => 271
  | 310 => 3
  | 350 => 13
  | 352 => 421
  | 371 => 3
  | 373 => 13
  | 413 => 5
  | 415 => 3
  | 433 => 509
  | 434 => 227
  | 436 => 7
  | 475 => 5
  | 476 => 5
  | 478 => 3
  | 496 => 3
  | 497 => 3
  | 499 => 37
  | 527 => 3
  | 529 => 59
  | 530 => 3
  | 532 => 3
  | 533 => 761
  | 535 => 3
  | 536 => 3
  | 538 => 3
  | 539 => 3
  | 541 => 17
  | 548 => 3
  | 550 => 17
  | 551 => 3
  | 553 => 3
  | 554 => 31
  | 556 => 3
  | 557 => 3
  | 559 => 3
  | 560 => 3
  | 562 => 421
  | 590 => 29
  | 592 => 5
  | 593 => 13
  | 595 => 5
  | 596 => 13
  | 598 => 11
  | 601 => 5
  | 602 => 5
  | 604 => 5
  | 611 => 5
  | 613 => 3
  | 614 => 1187
  | 616 => 7
  | 617 => 3
  | 619 => 7
  | 620 => 5
  | 622 => 271
  | 623 => 7
  | 625 => 3
  | 653 => 3
  | 655 => 7
  | 656 => 3
  | 658 => 3
  | 659 => 5
  | 661 => 3
  | 662 => 3
  | 664 => 3
  | 665 => 3
  | _ => 1

private def data : Case := ⟨2060915,2000000,[1735183],divisor⟩
private theorem checked : Checked data := by decide +kernel
theorem only_these {p : ℕ} (hp : RepresentsWith 2060915 p) (hb : p≤2000000) :
    p ∈ [1735183] := complete (c:=data) checked (by decide +kernel) hp hb

theorem failure : ¬ (∃ p q : ℕ, p≠q ∧ RepresentsWith 2060915 p ∧ p≤2000000 ∧ RepresentsWith 2060915 q ∧ q≤2000000) := by
  rintro ⟨p,q,pq,hp,bp,hq,bq⟩
  have mp := only_these hp bp
  have mq := only_these hq bq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq
  omega

#print axioms failure
end A154258.SharpPrimeBudgets.BasisFailure2000000Rank2
