import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget64000000Rank1

private def divisor : ℕ → ℕ
  | 60 => 5
  | 80 => 3
  | 82 => 3
  | 83 => 5
  | 102 => 197
  | 123 => 3
  | 143 => 3
  | 145 => 3
  | 146 => 7
  | 165 => 113
  | 186 => 5
  | 206 => 47
  | 208 => 7
  | 209 => 11
  | 228 => 11
  | 249 => 3
  | 269 => 2069
  | 271 => 509
  | 272 => 3
  | 291 => 3
  | 312 => 3
  | 332 => 23
  | 334 => 151
  | 335 => 7
  | 354 => 107
  | 375 => 13
  | 395 => 31
  | 397 => 167
  | 398 => 7
  | 417 => 3
  | 438 => 11
  | 458 => 3
  | 460 => 3
  | 461 => 11
  | 480 => 3
  | 501 => 43
  | 520 => 3
  | 521 => 5
  | 523 => 17
  | 524 => 3
  | 543 => 101
  | 564 => 661
  | 583 => 5
  | 584 => 3
  | 586 => 3
  | 587 => 41
  | 606 => 5
  | 627 => 3
  | 646 => 17
  | 647 => 3
  | 649 => 3
  | 650 => 17
  | 654 => 839
  | 657 => 523
  | 660 => 109
  | 663 => 7
  | 666 => 1697
  | 669 => 4441
  | 675 => 13
  | 678 => 17
  | 681 => 41
  | 684 => 3
  | 687 => 29
  | 690 => 23
  | 695 => 3163
  | 697 => 5
  | 698 => 17
  | 700 => 5
  | 701 => 353
  | 703 => 1699
  | 704 => 167
  | 706 => 5
  | 707 => 5
  | 709 => 5
  | 710 => 5
  | 712 => 569
  | 713 => 7
  | 717 => 2269
  | 720 => 11
  | 723 => 13
  | 726 => 7
  | 729 => 5
  | 732 => 1931
  | 738 => 3
  | 741 => 3
  | 744 => 3
  | 747 => 1039
  | 750 => 3
  | 753 => 3
  | 758 => 521
  | 760 => 3
  | 761 => 5
  | 763 => 11
  | 764 => 3
  | 766 => 5
  | 767 => 113
  | 769 => 11
  | 770 => 43
  | 772 => 3
  | 773 => 11
  | 775 => 13
  | 776 => 3
  | 780 => 3
  | 783 => 3
  | 786 => 3
  | 789 => 347
  | 792 => 3
  | 795 => 3
  | 801 => 3
  | 804 => 3
  | 807 => 3
  | 810 => 7
  | 813 => 3
  | 816 => 3
  | 821 => 5
  | 823 => 13
  | 824 => 7
  | 826 => 37
  | 827 => 5
  | 829 => 11
  | 830 => 5
  | 832 => 7
  | 833 => 53
  | _ => 1

private def data : Case := ⟨63877782,62892667,[62892667],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 63877782 p) (b : p≤62892667) :
    p ∈ [62892667] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_62892667 : RepresentsWith 63877782 62892667 := by
  refine ⟨by decide +kernel,by decide +kernel,21,16,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 21).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 62892667+(fibPair 21).1+(fibPair 16).1^2=63877782 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 63877782 p ∧ p≤62892667) ↔ p∈[62892667] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst p
    exact ⟨witness_62892667,by decide⟩

/-- Any budget valid for 1 distinct residual on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 5≤n → n≤64000000 →
      ∃ p : ℕ, RepresentsWith n p ∧ p≤K) : 62892667≤K := by
  by_contra! bad
  obtain ⟨p,hp,bp⟩ := all 63877782 (by decide) (by decide)
  have mp := only_these hp (show p≤62892667 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget64000000Rank1
