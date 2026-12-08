import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget16000000Rank2

private def divisor : ℕ → ℕ
  | 58 => 3
  | 59 => 7
  | 100 => 17
  | 101 => 3
  | 121 => 5
  | 122 => 5
  | 163 => 3
  | 164 => 461
  | 184 => 823
  | 185 => 3
  | 226 => 3
  | 227 => 5
  | 247 => 23
  | 248 => 37
  | 287 => 11
  | 289 => 7
  | 290 => 71
  | 308 => 13
  | 310 => 17
  | 311 => 17
  | 350 => 3
  | 352 => 13
  | 353 => 3
  | 371 => 7
  | 373 => 3
  | 374 => 7
  | 413 => 89
  | 415 => 7
  | 416 => 29
  | 434 => 3
  | 436 => 5
  | 437 => 3
  | 476 => 7
  | 478 => 251
  | 479 => 7
  | 497 => 11
  | 499 => 3
  | 500 => 29
  | 539 => 5
  | 541 => 3
  | 542 => 5
  | 559 => 13
  | 560 => 73
  | 562 => 3
  | 563 => 1979
  | 590 => 3
  | 592 => 29
  | 593 => 3
  | 595 => 3
  | 596 => 11
  | 598 => 3
  | 599 => 3
  | 601 => 3
  | 602 => 3
  | 604 => 23
  | 605 => 3
  | 611 => 1289
  | 613 => 1621
  | 614 => 5
  | 617 => 7
  | 619 => 5
  | 620 => 1999
  | 622 => 17
  | 623 => 643
  | 625 => 7
  | 626 => 251
  | 653 => 7
  | 655 => 3
  | 656 => 5
  | 658 => 7
  | 659 => 3
  | 661 => 5
  | 662 => 17
  | 664 => 941
  | 665 => 7
  | 667 => 3
  | 668 => 7
  | 674 => 3
  | 676 => 7
  | 677 => 3
  | 679 => 3
  | 680 => 29
  | 682 => 3
  | 683 => 3
  | 685 => 3
  | 686 => 3
  | 688 => 379
  | 689 => 3
  | 716 => 7
  | 718 => 3
  | 719 => 19
  | 721 => 7
  | 722 => 3
  | 724 => 7
  | 725 => 2729
  | 727 => 19
  | 728 => 7
  | 730 => 3
  | 731 => 7
  | 737 => 31
  | 739 => 5
  | 740 => 29
  | 742 => 5
  | 743 => 7
  | 745 => 19
  | 746 => 41
  | 748 => 5
  | 749 => 5
  | 751 => 5
  | 752 => 5
  | _ => 1

private def data : Case := ⟨15996409,15854191,[15482011,15854191],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 15996409 p) (b : p≤15854191) :
    p ∈ [15482011,15854191] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_15482011 : RepresentsWith 15996409 15482011 := by
  refine ⟨by decide +kernel,by decide +kernel,29,7,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 29).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 15482011+(fibPair 29).1+(fibPair 7).1^2=15996409 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_15854191 : RepresentsWith 15996409 15854191 := by
  refine ⟨by decide +kernel,by decide +kernel,11,14,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 11).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 15854191+(fibPair 11).1+(fibPair 14).1^2=15996409 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 15996409 p ∧ p≤15854191) ↔ p∈[15482011,15854191] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨witness_15482011,by decide⟩
    · exact ⟨witness_15854191,by decide⟩

/-- Any budget valid for 2 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤16000000 →
      ∃ p q : ℕ, p≠q ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K) : 15854191≤K := by
  by_contra! bad
  obtain ⟨p,q,pq,hp,bp,hq,bq⟩ := all 15996409 (by decide) (by decide)
  have mp := only_these hp (show p≤15854191 by omega)
  have mq := only_these hq (show q≤15854191 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget16000000Rank2
