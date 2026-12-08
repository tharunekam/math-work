import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget16000000Rank3

private def divisor : ℕ → ℕ
  | 56 => 7
  | 58 => 3
  | 59 => 7
  | 97 => 3
  | 98 => 3
  | 100 => 17
  | 101 => 3
  | 118 => 5
  | 119 => 5
  | 121 => 5
  | 122 => 5
  | 160 => 17
  | 161 => 11
  | 163 => 3
  | 164 => 461
  | 181 => 3
  | 182 => 3
  | 184 => 823
  | 185 => 3
  | 223 => 5
  | 224 => 5
  | 226 => 3
  | 227 => 5
  | 244 => 7
  | 247 => 23
  | 248 => 37
  | 286 => 13
  | 287 => 11
  | 289 => 7
  | 290 => 71
  | 307 => 41
  | 308 => 13
  | 310 => 17
  | 311 => 17
  | 349 => 3
  | 350 => 3
  | 352 => 13
  | 353 => 3
  | 370 => 89
  | 371 => 7
  | 373 => 3
  | 374 => 7
  | 412 => 547
  | 413 => 89
  | 415 => 7
  | 416 => 29
  | 433 => 3
  | 434 => 3
  | 436 => 5
  | 437 => 3
  | 475 => 2161
  | 476 => 7
  | 478 => 251
  | 479 => 7
  | 496 => 197
  | 497 => 11
  | 499 => 3
  | 500 => 29
  | 527 => 31
  | 529 => 3
  | 530 => 23
  | 532 => 5
  | 533 => 3
  | 535 => 277
  | 536 => 197
  | 538 => 5
  | 539 => 5
  | 541 => 3
  | 542 => 5
  | 548 => 5
  | 550 => 3
  | 551 => 11
  | 553 => 823
  | 554 => 3
  | 556 => 103
  | 557 => 5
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

private def data : Case := ⟨15996409,15942119,[15482011,15854191,15942119],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 15996409 p) (b : p≤15942119) :
    p ∈ [15482011,15854191,15942119] :=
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

theorem witness_15942119 : RepresentsWith 15996409 15942119 := by
  refine ⟨by decide +kernel,by decide +kernel,2,13,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 2).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 15942119+(fibPair 2).1+(fibPair 13).1^2=15996409 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 15996409 p ∧ p≤15942119) ↔ p∈[15482011,15854191,15942119] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨witness_15482011,by decide⟩
    · exact ⟨witness_15854191,by decide⟩
    · exact ⟨witness_15942119,by decide⟩

/-- Any budget valid for 3 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤16000000 →
      ∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K ∧ RepresentsWith n r ∧ r≤K) : 15942119≤K := by
  by_contra! bad
  obtain ⟨p,q,r,pq,pr,qr,hp,bp,hq,bq,hr,br⟩ := all 15996409 (by decide) (by decide)
  have mp := only_these hp (show p≤15942119 by omega)
  have mq := only_these hq (show q≤15942119 by omega)
  have mr := only_these hr (show r≤15942119 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq mr
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget16000000Rank3
