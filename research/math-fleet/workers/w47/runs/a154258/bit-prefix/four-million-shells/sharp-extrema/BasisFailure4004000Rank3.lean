import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SharpPrimeBudgets.BasisFailure4004000Rank3
private def divisor : ℕ → ℕ
  | 57 => 3
  | 76 => 61
  | 77 => 61
  | 79 => 3
  | 80 => 61
  | 99 => 5
  | 120 => 11
  | 139 => 17
  | 140 => 1123
  | 142 => 3
  | 143 => 263
  | 162 => 3
  | 183 => 7
  | 202 => 3
  | 203 => 3
  | 205 => 5
  | 206 => 3
  | 225 => 3
  | 246 => 557
  | 265 => 5
  | 266 => 5
  | 268 => 5
  | 269 => 5
  | 288 => 5
  | 309 => 13
  | 328 => 3
  | 329 => 3
  | 331 => 7
  | 332 => 3
  | 351 => 7
  | 372 => 3
  | 391 => 3
  | 392 => 3
  | 394 => 5
  | 395 => 3
  | 414 => 179
  | 435 => 71
  | 454 => 13
  | 455 => 449
  | 457 => 3
  | 458 => 17
  | 474 => 3
  | 495 => 5
  | 498 => 3
  | 506 => 7
  | 508 => 1279
  | 509 => 5
  | 511 => 7
  | 512 => 1571
  | 514 => 5
  | 515 => 13
  | 517 => 317
  | 518 => 7
  | 520 => 557
  | 521 => 7
  | 528 => 3
  | 531 => 3
  | 534 => 3
  | 537 => 7
  | 540 => 3
  | 549 => 3
  | 552 => 3
  | 555 => 3
  | 558 => 7
  | 561 => 3
  | 569 => 19
  | 571 => 3
  | 572 => 5
  | 574 => 13
  | 575 => 3
  | 577 => 5
  | 578 => 17
  | 580 => 367
  | 581 => 13
  | 583 => 3
  | 584 => 19
  | 591 => 7
  | 594 => 11
  | 597 => 29
  | 600 => 13
  | 603 => 13
  | 612 => 5
  | 615 => 5
  | 618 => 107
  | 621 => 3
  | 632 => 61
  | 634 => 3
  | 635 => 251
  | 637 => 13
  | 638 => 3
  | 640 => 641
  | 641 => 59
  | 644 => 13
  | 646 => 3
  | 647 => 71
  | 654 => 3
  | 657 => 3
  | 660 => 3
  | 663 => 31
  | 666 => 3
  | 675 => 5
  | 678 => 5
  | 681 => 7
  | 684 => 31
  | 687 => 7
  | 695 => 3
  | 697 => 13
  | 698 => 3
  | 700 => 3
  | 701 => 7
  | 703 => 3
  | 704 => 3
  | 706 => 3
  | 707 => 3
  | _ => 1

private def data : Case := ⟨4035578,4004000,[3149249,3645767],divisor⟩
private theorem checked : Checked data := by decide +kernel
theorem only_these {p : ℕ} (hp : RepresentsWith 4035578 p) (hb : p≤4004000) :
    p ∈ [3149249,3645767] := complete (c:=data) checked (by decide +kernel) hp hb

theorem failure : ¬ (∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧ RepresentsWith 4035578 p ∧ p≤4004000 ∧ RepresentsWith 4035578 q ∧ q≤4004000 ∧ RepresentsWith 4035578 r ∧ r≤4004000) := by
  rintro ⟨p,q,r,pq,pr,qr,hp,bp,hq,bq,hr,br⟩
  have mp := only_these hp bp
  have mq := only_these hq bq
  have mr := only_these hr br
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq mr
  omega

#print axioms failure
end A154258.SharpPrimeBudgets.BasisFailure4004000Rank3
