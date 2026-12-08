import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget8000000Rank1

private def divisor : ℕ → ℕ
  | 58 => 3
  | 59 => 7
  | 100 => 1973
  | 101 => 3
  | 121 => 13
  | 122 => 509
  | 163 => 3
  | 164 => 11
  | 184 => 379
  | 185 => 3
  | 226 => 3
  | 227 => 53
  | 247 => 5
  | 248 => 5
  | 289 => 7
  | 290 => 11
  | 310 => 223
  | 311 => 73
  | 352 => 11
  | 353 => 3
  | 373 => 3
  | 374 => 7
  | 415 => 7
  | 416 => 41
  | 436 => 13
  | 437 => 3
  | 478 => 13
  | 479 => 7
  | 499 => 3
  | 500 => 11
  | 541 => 3
  | 542 => 13
  | 560 => 11
  | 562 => 3
  | 563 => 89
  | 590 => 3
  | 592 => 797
  | 593 => 3
  | 595 => 3
  | 596 => 23
  | 598 => 3
  | 599 => 3
  | 601 => 3
  | 602 => 3
  | 604 => 23
  | 605 => 3
  | 611 => 79
  | 613 => 5
  | 614 => 263
  | 616 => 5
  | 617 => 7
  | 619 => 61
  | 620 => 19
  | 622 => 5
  | 623 => 5
  | 625 => 5
  | 626 => 5
  | 653 => 7
  | 655 => 3
  | 656 => 19
  | 658 => 5
  | 659 => 3
  | 661 => 7
  | 662 => 13
  | 664 => 5
  | 665 => 5
  | 667 => 3
  | 668 => 5
  | 674 => 3
  | 676 => 5
  | 677 => 3
  | 679 => 3
  | 680 => 47
  | 682 => 3
  | 683 => 3
  | 685 => 3
  | 686 => 3
  | 688 => 5
  | 689 => 3
  | 716 => 5
  | 718 => 3
  | 719 => 11
  | 721 => 7
  | 722 => 3
  | 724 => 7
  | 725 => 5
  | 727 => 53
  | 728 => 7
  | 730 => 3
  | _ => 1

private def data : Case := ⟨7992133,7774979,[7774979],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 7992133 p) (b : p≤7774979) :
    p ∈ [7774979] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_7774979 : RepresentsWith 7992133 7774979 := by
  refine ⟨by decide +kernel,by decide +kernel,25,14,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 25).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 7774979+(fibPair 25).1+(fibPair 14).1^2=7992133 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 7992133 p ∧ p≤7774979) ↔ p∈[7774979] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst p
    exact ⟨witness_7774979,by decide⟩

/-- Any budget valid for 1 distinct residual on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 5≤n → n≤8000000 →
      ∃ p : ℕ, RepresentsWith n p ∧ p≤K) : 7774979≤K := by
  by_contra! bad
  obtain ⟨p,hp,bp⟩ := all 7992133 (by decide) (by decide)
  have mp := only_these hp (show p≤7774979 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget8000000Rank1
