import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget16000000Rank1

private def divisor : ℕ → ℕ
  | 58 => 7
  | 59 => 3
  | 100 => 13
  | 101 => 41
  | 121 => 3
  | 122 => 5
  | 163 => 421
  | 164 => 3
  | 184 => 239
  | 185 => 7
  | 226 => 5
  | 227 => 3
  | 247 => 3
  | 248 => 59
  | 289 => 3
  | 290 => 1283
  | 310 => 3
  | 311 => 13
  | 352 => 2557
  | 353 => 7
  | 373 => 7
  | 374 => 3
  | 415 => 3
  | 416 => 607
  | 436 => 5
  | 437 => 5
  | 478 => 3
  | 479 => 79
  | 499 => 41
  | 500 => 3
  | 541 => 5
  | 542 => 3
  | 562 => 2879
  | 563 => 3
  | 599 => 7
  | 601 => 7
  | 602 => 73
  | 604 => 863
  | 605 => 13
  | 611 => 11
  | 613 => 3
  | 614 => 5
  | 616 => 73
  | 617 => 3
  | 619 => 5
  | 620 => 11
  | 622 => 3643
  | 623 => 23
  | 625 => 3
  | 626 => 83
  | 653 => 3
  | 655 => 37
  | 656 => 3
  | 658 => 3
  | 659 => 7
  | 661 => 3
  | 662 => 3
  | 664 => 3
  | 665 => 3
  | 667 => 7
  | 668 => 3
  | 674 => 7
  | 676 => 311
  | 677 => 5
  | 679 => 7
  | 680 => 11
  | 682 => 5
  | 683 => 11
  | 685 => 13
  | 686 => 7
  | 688 => 13
  | 689 => 7
  | 716 => 3
  | 718 => 13
  | 719 => 3
  | 721 => 3
  | 722 => 7
  | 724 => 3
  | 725 => 3
  | 727 => 3
  | 728 => 3
  | 730 => 7
  | 731 => 3
  | 737 => 421
  | 739 => 3
  | 740 => 17
  | 742 => 5
  | 743 => 3
  | 745 => 19
  | 746 => 13
  | 748 => 5
  | 749 => 5
  | 751 => 3
  | 752 => 5
  | _ => 1

private def data : Case := ⟨15931049,15610213,[15610213],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 15931049 p) (b : p≤15610213) :
    p ∈ [15610213] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_15610213 : RepresentsWith 15931049 15610213 := by
  refine ⟨by decide +kernel,by decide +kernel,28,10,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 28).1 ∨ Odd (fibPair 10).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 15610213+(fibPair 28).1+(fibPair 10).1^2=15931049 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 15931049 p ∧ p≤15610213) ↔ p∈[15610213] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst p
    exact ⟨witness_15610213,by decide⟩

/-- Any budget valid for 1 distinct residual on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 5≤n → n≤16000000 →
      ∃ p : ℕ, RepresentsWith n p ∧ p≤K) : 15610213≤K := by
  by_contra! bad
  obtain ⟨p,hp,bp⟩ := all 15931049 (by decide) (by decide)
  have mp := only_these hp (show p≤15610213 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget16000000Rank1
