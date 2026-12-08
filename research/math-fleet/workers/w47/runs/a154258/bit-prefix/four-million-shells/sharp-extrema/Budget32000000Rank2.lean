import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget32000000Rank2

private def divisor : ℕ → ℕ
  | 58 => 131
  | 59 => 7
  | 61 => 11
  | 100 => 3
  | 101 => 5179
  | 103 => 691
  | 121 => 53
  | 122 => 3
  | 124 => 3
  | 163 => 61
  | 164 => 37
  | 166 => 31
  | 184 => 3
  | 185 => 23
  | 187 => 61
  | 226 => 83
  | 227 => 47
  | 229 => 5
  | 247 => 89
  | 248 => 3
  | 250 => 3
  | 289 => 7
  | 290 => 3
  | 292 => 3
  | 310 => 5
  | 311 => 3
  | 313 => 3
  | 352 => 3
  | 353 => 5
  | 355 => 29
  | 373 => 5
  | 374 => 5
  | 376 => 67
  | 415 => 7
  | 416 => 3
  | 418 => 3
  | 436 => 3
  | 437 => 131
  | 439 => 5
  | 476 => 3
  | 478 => 89
  | 479 => 3
  | 481 => 3
  | 497 => 5
  | 499 => 5
  | 500 => 5
  | 502 => 17
  | 539 => 17
  | 541 => 43
  | 542 => 163
  | 544 => 5
  | 559 => 13
  | 560 => 509
  | 562 => 13
  | 563 => 2609
  | 565 => 67
  | 590 => 937
  | 592 => 3
  | 593 => 5
  | 595 => 13
  | 596 => 3
  | 598 => 5
  | 599 => 23
  | 601 => 23
  | 602 => 13
  | 604 => 3
  | 605 => 101
  | 607 => 509
  | 611 => 3
  | 613 => 37
  | 614 => 3
  | 616 => 3
  | 617 => 7
  | 619 => 3
  | 620 => 3
  | 622 => 3
  | 623 => 3
  | 625 => 7
  | 626 => 3
  | 628 => 3
  | 653 => 7
  | 655 => 89
  | 656 => 17
  | 658 => 7
  | 659 => 11
  | 661 => 7
  | 662 => 11
  | 664 => 17
  | 665 => 7
  | 667 => 113
  | 668 => 7
  | 670 => 11
  | 674 => 11
  | 676 => 3
  | 677 => 53
  | 679 => 17
  | 680 => 3
  | 682 => 17
  | 683 => 11
  | 685 => 139
  | 686 => 113
  | 688 => 3
  | 689 => 2549
  | 691 => 11
  | 716 => 7
  | 718 => 5
  | 719 => 43
  | 721 => 5
  | 722 => 127
  | 724 => 7
  | 725 => 19
  | 727 => 5
  | 728 => 5
  | 730 => 5
  | 731 => 5
  | 733 => 59
  | 737 => 3
  | 739 => 1787
  | 740 => 3
  | 742 => 3
  | 743 => 5
  | 745 => 3
  | 746 => 3
  | 748 => 3
  | 749 => 3
  | 751 => 7
  | 752 => 3
  | 754 => 3
  | 779 => 3
  | 781 => 5
  | 782 => 3
  | 784 => 3
  | 787 => 3
  | 788 => 3
  | 790 => 3
  | 791 => 3
  | 793 => 5
  | 794 => 3
  | _ => 1

private def data : Case := ⟨31816941,31668047,[7658683,31668047],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 31816941 p) (b : p≤31668047) :
    p ∈ [7658683,31668047] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_7658683 : RepresentsWith 31816941 7658683 := by
  refine ⟨by decide +kernel,by decide +kernel,37,8,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 37).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 7658683+(fibPair 37).1+(fibPair 8).1^2=31816941 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_31668047 : RepresentsWith 31816941 31668047 := by
  refine ⟨by decide +kernel,by decide +kernel,20,14,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 20).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 31668047+(fibPair 20).1+(fibPair 14).1^2=31816941 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 31816941 p ∧ p≤31668047) ↔ p∈[7658683,31668047] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨witness_7658683,by decide⟩
    · exact ⟨witness_31668047,by decide⟩

/-- Any budget valid for 2 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤32000000 →
      ∃ p q : ℕ, p≠q ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K) : 31668047≤K := by
  by_contra! bad
  obtain ⟨p,q,pq,hp,bp,hq,bq⟩ := all 31816941 (by decide) (by decide)
  have mp := only_these hp (show p≤31668047 by omega)
  have mq := only_these hq (show q≤31668047 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget32000000Rank2
