import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget64000000Rank3

private def divisor : ℕ → ℕ
  | 56 => 11
  | 58 => 11
  | 59 => 3853
  | 61 => 13
  | 62 => 5
  | 98 => 167
  | 100 => 3
  | 101 => 109
  | 103 => 29
  | 104 => 3
  | 119 => 3
  | 121 => 59
  | 122 => 3
  | 124 => 3
  | 125 => 1013
  | 161 => 13
  | 164 => 41
  | 166 => 7
  | 167 => 67
  | 182 => 1021
  | 184 => 3
  | 185 => 17
  | 187 => 17
  | 188 => 3
  | 224 => 97
  | 226 => 17
  | 227 => 17
  | 229 => 5
  | 230 => 17
  | 245 => 3
  | 247 => 11
  | 248 => 3
  | 250 => 3
  | 251 => 17
  | 287 => 3
  | 289 => 13
  | 290 => 3
  | 292 => 3
  | 293 => 73
  | 308 => 3
  | 310 => 5
  | 311 => 3
  | 313 => 3
  | 314 => 149
  | 350 => 5
  | 352 => 3
  | 353 => 5
  | 355 => 487
  | 356 => 3
  | 371 => 5
  | 373 => 5
  | 374 => 5
  | 376 => 5653
  | 377 => 7
  | 413 => 3
  | 415 => 11
  | 416 => 3
  | 418 => 3
  | 419 => 5
  | 434 => 47
  | 436 => 3
  | 437 => 47
  | 439 => 5
  | 440 => 3
  | 476 => 3
  | 478 => 11
  | 479 => 3
  | 481 => 3
  | 482 => 5
  | 497 => 5
  | 499 => 5
  | 500 => 5
  | 502 => 7
  | 503 => 23
  | 538 => 7
  | 539 => 311
  | 541 => 17
  | 542 => 17
  | 544 => 5
  | 545 => 17
  | 556 => 37
  | 557 => 7
  | 559 => 7
  | 560 => 17
  | 562 => 13
  | 563 => 31
  | 565 => 7
  | 566 => 23
  | 590 => 19
  | 592 => 3
  | 593 => 5
  | 595 => 13
  | 596 => 3
  | 598 => 5
  | 599 => 73
  | 601 => 251
  | 602 => 13
  | 604 => 3
  | 605 => 19
  | 607 => 19
  | 608 => 3
  | 611 => 3
  | 613 => 11
  | 614 => 3
  | 616 => 3
  | 617 => 13
  | 619 => 3
  | 620 => 3
  | 622 => 3
  | 623 => 3
  | 625 => 11
  | 626 => 3
  | 628 => 3
  | 629 => 13
  | 653 => 271
  | 655 => 7
  | 656 => 53
  | 658 => 1583
  | 659 => 73
  | 661 => 1109
  | 662 => 71
  | 664 => 4219
  | 665 => 11
  | 667 => 11
  | 668 => 107
  | 670 => 37
  | 671 => 7
  | 674 => 199
  | 676 => 3
  | 677 => 17
  | 679 => 2129
  | 680 => 3
  | 682 => 1609
  | 685 => 17
  | 686 => 11
  | 688 => 3
  | 689 => 43
  | 691 => 29
  | 692 => 3
  | 716 => 79
  | 718 => 5
  | 719 => 41
  | 721 => 5
  | 722 => 1901
  | 724 => 4007
  | 725 => 1999
  | 727 => 5
  | 728 => 5
  | 730 => 5
  | 731 => 5
  | 733 => 2441
  | 734 => 7
  | 737 => 3
  | 739 => 467
  | 740 => 3
  | 742 => 3
  | 743 => 5
  | 745 => 3
  | 746 => 3
  | 748 => 3
  | 749 => 3
  | 751 => 83
  | 752 => 3
  | 754 => 3
  | 755 => 509
  | 779 => 3
  | 781 => 5
  | 782 => 3
  | 784 => 3
  | 785 => 199
  | 787 => 3
  | 788 => 3
  | 790 => 3
  | 791 => 3
  | 793 => 5
  | 794 => 3
  | 796 => 3
  | 800 => 3
  | 802 => 7
  | 803 => 3
  | 805 => 3
  | 806 => 347
  | 808 => 3
  | 809 => 3
  | 811 => 3
  | 812 => 3
  | 814 => 199
  | 815 => 3
  | 817 => 3
  | _ => 1

private def data : Case := ⟨63955671,63833837,[61769441,62981489,63833837],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 63955671 p) (b : p≤63833837) :
    p ∈ [61769441,62981489,63833837] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_61769441 : RepresentsWith 63955671 61769441 := by
  refine ⟨by decide +kernel,by decide +kernel,32,11,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 32).1 ∨ Odd (fibPair 11).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 61769441+(fibPair 32).1+(fibPair 11).1^2=63955671 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_62981489 : RepresentsWith 63955671 62981489 := by
  refine ⟨by decide +kernel,by decide +kernel,7,16,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 7).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 62981489+(fibPair 7).1+(fibPair 16).1^2=63955671 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_63833837 : RepresentsWith 63955671 63833837 := by
  refine ⟨by decide +kernel,by decide +kernel,26,8,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 26).1 ∨ Odd (fibPair 8).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 63833837+(fibPair 26).1+(fibPair 8).1^2=63955671 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 63955671 p ∧ p≤63833837) ↔ p∈[61769441,62981489,63833837] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨witness_61769441,by decide⟩
    · exact ⟨witness_62981489,by decide⟩
    · exact ⟨witness_63833837,by decide⟩

/-- Any budget valid for 3 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤64000000 →
      ∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K ∧ RepresentsWith n r ∧ r≤K) : 63833837≤K := by
  by_contra! bad
  obtain ⟨p,q,r,pq,pr,qr,hp,bp,hq,bq,hr,br⟩ := all 63955671 (by decide) (by decide)
  have mp := only_these hp (show p≤63833837 by omega)
  have mq := only_these hq (show q≤63833837 by omega)
  have mr := only_these hr (show r≤63833837 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq mr
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget64000000Rank3
