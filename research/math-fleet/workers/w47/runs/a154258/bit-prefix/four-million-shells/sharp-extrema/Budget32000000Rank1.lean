import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget32000000Rank1

private def divisor : ℕ → ℕ
  | 60 => 3
  | 79 => 3
  | 80 => 5
  | 82 => 761
  | 102 => 79
  | 123 => 5
  | 142 => 3
  | 143 => 3989
  | 145 => 29
  | 165 => 3
  | 186 => 7
  | 205 => 17
  | 206 => 3
  | 208 => 3
  | 228 => 3
  | 249 => 307
  | 268 => 307
  | 269 => 97
  | 271 => 7
  | 291 => 71
  | 312 => 1913
  | 331 => 7
  | 332 => 3
  | 334 => 3
  | 354 => 7
  | 375 => 3
  | 394 => 7
  | 395 => 3
  | 397 => 3
  | 417 => 277
  | 438 => 5
  | 457 => 3
  | 458 => 73
  | 460 => 113
  | 480 => 31
  | 501 => 3
  | 520 => 929
  | 521 => 7
  | 523 => 337
  | 543 => 3
  | 564 => 3
  | 583 => 3
  | 584 => 17
  | 586 => 13
  | 603 => 5
  | 606 => 11
  | 615 => 13
  | 618 => 13
  | 621 => 3
  | 624 => 179
  | 627 => 1153
  | 632 => 5
  | 634 => 3
  | 635 => 13
  | 637 => 109
  | 638 => 3
  | 640 => 11
  | 641 => 5
  | 643 => 179
  | 644 => 17
  | 646 => 3
  | 647 => 557
  | 649 => 5
  | 654 => 3
  | 657 => 3
  | 660 => 3
  | 663 => 17
  | 666 => 3
  | 669 => 3
  | 675 => 17
  | 678 => 7
  | 681 => 7
  | 684 => 29
  | 687 => 7
  | 690 => 7
  | 695 => 3
  | 697 => 11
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
  | 717 => 3
  | 720 => 3
  | 723 => 3
  | 726 => 251
  | 729 => 3
  | 732 => 3
  | 738 => 311
  | 741 => 31
  | 744 => 5
  | 747 => 3
  | 750 => 251
  | 753 => 5
  | 758 => 17
  | 760 => 5
  | 761 => 11
  | 763 => 5
  | 764 => 877
  | 766 => 2087
  | 767 => 431
  | 769 => 5
  | 770 => 5
  | 772 => 5
  | 773 => 5
  | 780 => 5
  | 783 => 5
  | 786 => 17
  | 789 => 3
  | 792 => 163
  | 795 => 17
  | _ => 1

private def data : Case := ⟨31873556,31359323,[31359323],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 31873556 p) (b : p≤31359323) :
    p ∈ [31359323] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_31359323 : RepresentsWith 31873556 31359323 := by
  refine ⟨by decide +kernel,by decide +kernel,29,3,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 29).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 31359323+(fibPair 29).1+(fibPair 3).1^2=31873556 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 31873556 p ∧ p≤31359323) ↔ p∈[31359323] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst p
    exact ⟨witness_31359323,by decide⟩

/-- Any budget valid for 1 distinct residual on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 5≤n → n≤32000000 →
      ∃ p : ℕ, RepresentsWith n p ∧ p≤K) : 31359323≤K := by
  by_contra! bad
  obtain ⟨p,hp,bp⟩ := all 31873556 (by decide) (by decide)
  have mp := only_these hp (show p≤31359323 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget32000000Rank1
