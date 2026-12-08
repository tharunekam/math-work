import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SharpPrimeBudgets.BasisFailure8000000Rank3
private def divisor : ℕ → ℕ
  | 56 => 5
  | 58 => 3
  | 59 => 5
  | 98 => 3
  | 100 => 17
  | 101 => 3
  | 119 => 487
  | 121 => 19
  | 122 => 13
  | 161 => 7
  | 163 => 3
  | 164 => 7
  | 182 => 3
  | 184 => 5
  | 185 => 3
  | 224 => 7
  | 226 => 3
  | 227 => 7
  | 245 => 1187
  | 247 => 43
  | 248 => 31
  | 287 => 17
  | 289 => 19
  | 290 => 19
  | 308 => 7
  | 310 => 17
  | 311 => 7
  | 350 => 3
  | 352 => 7
  | 353 => 3
  | 371 => 317
  | 373 => 3
  | 374 => 79
  | 413 => 5
  | 415 => 5
  | 416 => 5
  | 434 => 3
  | 436 => 2371
  | 437 => 3
  | 476 => 5
  | 478 => 5
  | 479 => 5
  | 497 => 7
  | 499 => 3
  | 500 => 7
  | 538 => 251
  | 539 => 7
  | 541 => 3
  | 542 => 7
  | 548 => 7
  | 550 => 3
  | 551 => 17
  | 553 => 7
  | 554 => 3
  | 556 => 7
  | 557 => 251
  | 559 => 17
  | 560 => 7
  | 562 => 3
  | 563 => 7
  | 590 => 3
  | 592 => 5
  | 593 => 3
  | 595 => 3
  | 596 => 677
  | 598 => 3
  | 599 => 3
  | 601 => 3
  | 602 => 3
  | 604 => 5
  | 605 => 3
  | 611 => 5
  | 613 => 461
  | 614 => 17
  | 616 => 1307
  | 617 => 5
  | 619 => 43
  | 620 => 5
  | 622 => 17
  | 623 => 463
  | 625 => 109
  | 626 => 37
  | 653 => 5
  | 655 => 3
  | 656 => 29
  | 658 => 17
  | 659 => 3
  | 661 => 17
  | 662 => 5
  | 665 => 109
  | 667 => 3
  | 668 => 19
  | 674 => 3
  | 676 => 19
  | 677 => 3
  | 679 => 3
  | 680 => 5
  | 682 => 3
  | 683 => 3
  | 685 => 3
  | 686 => 3
  | 688 => 7
  | 689 => 3
  | 716 => 13
  | 718 => 3
  | 719 => 193
  | 721 => 1213
  | 722 => 3
  | 724 => 1373
  | 725 => 173
  | 727 => 13
  | 728 => 359
  | 730 => 3
  | _ => 1

private def data : Case := ⟨8096305,8000000,[6695747],divisor⟩
private theorem checked : Checked data := by decide +kernel
theorem only_these {p : ℕ} (hp : RepresentsWith 8096305 p) (hb : p≤8000000) :
    p ∈ [6695747] := complete (c:=data) checked (by decide +kernel) hp hb

theorem failure : ¬ (∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧ RepresentsWith 8096305 p ∧ p≤8000000 ∧ RepresentsWith 8096305 q ∧ q≤8000000 ∧ RepresentsWith 8096305 r ∧ r≤8000000) := by
  rintro ⟨p,q,r,pq,pr,qr,hp,bp,hq,bq,hr,br⟩
  have mp := only_these hp bp
  have mq := only_these hq bq
  have mr := only_these hr br
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq mr
  omega

#print axioms failure
end A154258.SharpPrimeBudgets.BasisFailure8000000Rank3
