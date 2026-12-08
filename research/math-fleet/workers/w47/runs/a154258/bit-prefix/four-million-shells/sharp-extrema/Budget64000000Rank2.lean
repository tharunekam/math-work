import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget64000000Rank2

private def divisor : ℕ → ℕ
  | 60 => 3
  | 79 => 3
  | 80 => 31
  | 82 => 5
  | 83 => 3
  | 102 => 43
  | 123 => 41
  | 142 => 3
  | 143 => 11
  | 145 => 13
  | 146 => 3
  | 165 => 3
  | 186 => 7
  | 205 => 5
  | 206 => 3
  | 208 => 3
  | 209 => 7
  | 228 => 3
  | 249 => 13
  | 268 => 5
  | 269 => 5
  | 271 => 7
  | 272 => 11
  | 291 => 389
  | 312 => 5
  | 331 => 7
  | 332 => 3
  | 334 => 3
  | 335 => 17
  | 354 => 5
  | 375 => 3
  | 394 => 5
  | 395 => 3
  | 397 => 3
  | 398 => 67
  | 417 => 17
  | 438 => 11
  | 457 => 3
  | 458 => 17
  | 460 => 17
  | 461 => 3
  | 480 => 1907
  | 501 => 3
  | 520 => 11
  | 521 => 7
  | 523 => 29
  | 524 => 5
  | 543 => 3
  | 564 => 3
  | 583 => 3
  | 584 => 31
  | 586 => 419
  | 587 => 3
  | 627 => 419
  | 644 => 3109
  | 646 => 3
  | 647 => 1093
  | 649 => 11
  | 650 => 3
  | 654 => 3
  | 657 => 3
  | 660 => 3
  | 663 => 991
  | 666 => 3
  | 669 => 3
  | 675 => 5
  | 678 => 5
  | 681 => 7
  | 684 => 3919
  | 687 => 7
  | 690 => 7
  | 695 => 3
  | 697 => 53
  | 698 => 3
  | 700 => 3
  | 701 => 7
  | 703 => 3
  | 704 => 3
  | 706 => 3
  | 707 => 3
  | 709 => 7
  | 710 => 3
  | 712 => 3
  | 713 => 5
  | 717 => 3
  | 720 => 3
  | 723 => 3
  | 726 => 5
  | 729 => 3
  | 732 => 3
  | 738 => 47
  | 741 => 37
  | 744 => 101
  | 747 => 3
  | 750 => 7247
  | 753 => 29
  | 758 => 5
  | 760 => 41
  | 761 => 13
  | 763 => 11
  | 764 => 5
  | 766 => 17
  | 767 => 5
  | 769 => 11
  | 770 => 101
  | 772 => 29
  | 773 => 11
  | 775 => 5
  | 776 => 13
  | 780 => 41
  | 783 => 13
  | 786 => 5
  | 789 => 3
  | 792 => 47
  | 795 => 5
  | 801 => 5
  | 804 => 5
  | 807 => 29
  | 810 => 3
  | 813 => 1487
  | 816 => 2707
  | 821 => 3
  | 823 => 7
  | 824 => 3
  | 826 => 3
  | 827 => 31
  | 829 => 3
  | 830 => 3
  | 832 => 3
  | 833 => 3
  | _ => 1

private def data : Case := ⟨63872348,62986019,[56877481,62986019],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 63872348 p) (b : p≤62986019) :
    p ∈ [56877481,62986019] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_56877481 : RepresentsWith 63872348 56877481 := by
  refine ⟨by decide +kernel,by decide +kernel,28,18,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 28).1 ∨ Odd (fibPair 18).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 56877481+(fibPair 28).1+(fibPair 18).1^2=63872348 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_62986019 : RepresentsWith 63872348 62986019 := by
  refine ⟨by decide +kernel,by decide +kernel,29,15,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 29).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 62986019+(fibPair 29).1+(fibPair 15).1^2=63872348 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 63872348 p ∧ p≤62986019) ↔ p∈[56877481,62986019] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨witness_56877481,by decide⟩
    · exact ⟨witness_62986019,by decide⟩

/-- Any budget valid for 2 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤64000000 →
      ∃ p q : ℕ, p≠q ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K) : 62986019≤K := by
  by_contra! bad
  obtain ⟨p,q,pq,hp,bp,hq,bq⟩ := all 63872348 (by decide) (by decide)
  have mp := only_these hp (show p≤62986019 by omega)
  have mq := only_these hq (show q≤62986019 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget64000000Rank2
