import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SharpPrimeBudgets.BasisFailure2000000Rank3
private def divisor : ℕ → ℕ
  | 55 => 3
  | 56 => 3
  | 58 => 11
  | 97 => 7
  | 98 => 83
  | 100 => 17
  | 118 => 199
  | 119 => 311
  | 121 => 3
  | 160 => 3
  | 161 => 3
  | 163 => 211
  | 181 => 13
  | 184 => 7
  | 223 => 3
  | 224 => 3
  | 226 => 19
  | 244 => 317
  | 245 => 11
  | 247 => 3
  | 286 => 101
  | 287 => 17
  | 289 => 3
  | 307 => 5
  | 308 => 5
  | 310 => 3
  | 349 => 5
  | 350 => 5
  | 352 => 5
  | 370 => 3
  | 371 => 3
  | 373 => 5
  | 412 => 13
  | 413 => 11
  | 415 => 3
  | 433 => 7
  | 434 => 233
  | 436 => 211
  | 475 => 41
  | 476 => 11
  | 478 => 3
  | 491 => 23
  | 493 => 3
  | 494 => 3
  | 496 => 3
  | 497 => 3
  | 499 => 5
  | 527 => 3
  | 529 => 41
  | 530 => 3
  | 532 => 3
  | 533 => 5
  | 535 => 3
  | 536 => 3
  | 538 => 3
  | 539 => 3
  | 541 => 23
  | 548 => 3
  | 550 => 271
  | 551 => 3
  | 553 => 3
  | 554 => 23
  | 556 => 3
  | 557 => 3
  | 559 => 3
  | 560 => 3
  | 562 => 23
  | 590 => 19
  | 592 => 13
  | 593 => 5
  | 595 => 37
  | 596 => 137
  | 598 => 5
  | 599 => 457
  | 601 => 17
  | 602 => 617
  | 604 => 19
  | 613 => 3
  | 614 => 17
  | 616 => 23
  | 617 => 3
  | 619 => 223
  | 620 => 739
  | 622 => 17
  | 623 => 11
  | 625 => 3
  | 653 => 3
  | 655 => 11
  | 656 => 3
  | 658 => 3
  | 659 => 17
  | 661 => 3
  | 662 => 3
  | 664 => 3
  | 665 => 3
  | _ => 1

private def data : Case := ⟨2028971,2000000,[1514741,1886821],divisor⟩
private theorem checked : Checked data := by decide +kernel
theorem only_these {p : ℕ} (hp : RepresentsWith 2028971 p) (hb : p≤2000000) :
    p ∈ [1514741,1886821] := complete (c:=data) checked (by decide +kernel) hp hb

theorem failure : ¬ (∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧ RepresentsWith 2028971 p ∧ p≤2000000 ∧ RepresentsWith 2028971 q ∧ q≤2000000 ∧ RepresentsWith 2028971 r ∧ r≤2000000) := by
  rintro ⟨p,q,r,pq,pr,qr,hp,bp,hq,bq,hr,br⟩
  have mp := only_these hp bp
  have mq := only_these hq bq
  have mr := only_these hr br
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq mr
  omega

#print axioms failure
end A154258.SharpPrimeBudgets.BasisFailure2000000Rank3
