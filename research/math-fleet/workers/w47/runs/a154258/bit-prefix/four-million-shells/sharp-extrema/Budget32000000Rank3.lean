import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget32000000Rank3

private def divisor : ℕ → ℕ
  | 56 => 3
  | 58 => 17
  | 59 => 3
  | 61 => 3
  | 98 => 31
  | 100 => 31
  | 101 => 331
  | 103 => 5
  | 119 => 5
  | 121 => 3
  | 122 => 5
  | 124 => 607
  | 161 => 3
  | 163 => 59
  | 164 => 3
  | 166 => 3
  | 182 => 97
  | 184 => 73
  | 185 => 13
  | 187 => 347
  | 224 => 3
  | 226 => 5
  | 227 => 3
  | 229 => 3
  | 245 => 5273
  | 247 => 3
  | 248 => 29
  | 250 => 11
  | 287 => 13
  | 289 => 3
  | 290 => 599
  | 292 => 5
  | 308 => 79
  | 310 => 3
  | 311 => 499
  | 313 => 13
  | 350 => 13
  | 352 => 17
  | 353 => 17
  | 355 => 17
  | 371 => 3
  | 373 => 13
  | 374 => 3
  | 376 => 3
  | 413 => 19
  | 415 => 3
  | 416 => 13
  | 418 => 11
  | 434 => 5
  | 436 => 5
  | 437 => 5
  | 439 => 2111
  | 476 => 4219
  | 478 => 3
  | 479 => 97
  | 481 => 7
  | 496 => 3
  | 497 => 3
  | 499 => 29
  | 500 => 3
  | 502 => 3
  | 535 => 3
  | 536 => 3
  | 538 => 3
  | 539 => 3
  | 541 => 5
  | 542 => 3
  | 544 => 3
  | 548 => 3
  | 550 => 431
  | 551 => 3
  | 553 => 3
  | 554 => 5
  | 556 => 3
  | 557 => 3
  | 559 => 3
  | 560 => 3
  | 562 => 79
  | 563 => 3
  | 565 => 3
  | 590 => 7
  | 592 => 23
  | 593 => 11
  | 595 => 7
  | 596 => 13
  | 598 => 7
  | 599 => 23
  | 601 => 23
  | 602 => 7
  | 604 => 47
  | 605 => 7
  | 607 => 13
  | 611 => 11
  | 613 => 3
  | 614 => 5
  | 616 => 641
  | 617 => 3
  | 619 => 5
  | 620 => 11
  | 625 => 3
  | 626 => 3617
  | 628 => 11
  | 653 => 3
  | 655 => 4903
  | 656 => 3
  | 658 => 3
  | 659 => 11
  | 661 => 3
  | 662 => 3
  | 664 => 3
  | 665 => 3
  | 667 => 127
  | 668 => 3
  | 670 => 3
  | 674 => 11
  | 676 => 13
  | 677 => 5
  | 679 => 197
  | 680 => 11
  | 682 => 5
  | 683 => 11
  | 685 => 109
  | 686 => 127
  | 688 => 23
  | 689 => 857
  | 691 => 11
  | 716 => 3
  | 718 => 101
  | 719 => 3
  | 721 => 3
  | 722 => 1283
  | 724 => 3
  | 725 => 3
  | 727 => 3
  | 728 => 3
  | 730 => 31
  | 731 => 3
  | 733 => 3
  | 737 => 17
  | 739 => 3
  | 740 => 13
  | 742 => 5
  | 743 => 3
  | 745 => 73
  | 746 => 149
  | 748 => 5
  | 749 => 5
  | 751 => 3
  | 752 => 5
  | 754 => 13
  | 779 => 17
  | 781 => 3
  | 782 => 997
  | 784 => 61
  | 785 => 3
  | 787 => 11
  | 788 => 13
  | 790 => 23
  | 791 => 19
  | 793 => 3
  | 794 => 13
  | _ => 1

private def data : Case := ⟨31975319,31899853,[31318961,31406801,31899853],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 31975319 p) (b : p≤31899853) :
    p ∈ [31318961,31406801,31899853] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_31318961 : RepresentsWith 31975319 31318961 := by
  refine ⟨by decide +kernel,by decide +kernel,29,14,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 29).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 31318961+(fibPair 29).1+(fibPair 14).1^2=31975319 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_31406801 : RepresentsWith 31975319 31406801 := by
  refine ⟨by decide +kernel,by decide +kernel,29,13,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 29).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 31406801+(fibPair 29).1+(fibPair 13).1^2=31975319 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_31899853 : RepresentsWith 31975319 31899853 := by
  refine ⟨by decide +kernel,by decide +kernel,25,8,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 25).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 31899853+(fibPair 25).1+(fibPair 8).1^2=31975319 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 31975319 p ∧ p≤31899853) ↔ p∈[31318961,31406801,31899853] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨witness_31318961,by decide⟩
    · exact ⟨witness_31406801,by decide⟩
    · exact ⟨witness_31899853,by decide⟩

/-- Any budget valid for 3 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤32000000 →
      ∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K ∧ RepresentsWith n r ∧ r≤K) : 31899853≤K := by
  by_contra! bad
  obtain ⟨p,q,r,pq,pr,qr,hp,bp,hq,bq,hr,br⟩ := all 31975319 (by decide) (by decide)
  have mp := only_these hp (show p≤31899853 by omega)
  have mq := only_these hq (show q≤31899853 by omega)
  have mr := only_these hr (show r≤31899853 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq mr
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget32000000Rank3
