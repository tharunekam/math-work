import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget4004000Rank1

private def divisor : ℕ → ℕ
  | 58 => 19
  | 59 => 3
  | 100 => 11
  | 101 => 17
  | 121 => 3
  | 122 => 13
  | 163 => 131
  | 164 => 3
  | 184 => 13
  | 185 => 839
  | 226 => 1229
  | 227 => 3
  | 247 => 3
  | 248 => 5
  | 289 => 3
  | 290 => 349
  | 310 => 3
  | 311 => 17
  | 352 => 1103
  | 353 => 11
  | 373 => 19
  | 374 => 3
  | 415 => 3
  | 416 => 19
  | 436 => 19
  | 437 => 13
  | 478 => 3
  | 479 => 13
  | 497 => 3
  | 499 => 47
  | 500 => 3
  | 539 => 3
  | 541 => 67
  | 542 => 3
  | 559 => 3
  | 560 => 3
  | 562 => 41
  | 563 => 3
  | 590 => 7
  | 592 => 13
  | 593 => 17
  | 595 => 7
  | 596 => 19
  | 598 => 7
  | 599 => 131
  | 601 => 17
  | 602 => 7
  | 604 => 1429
  | 605 => 7
  | 611 => 643
  | 613 => 3
  | 614 => 17
  | 616 => 5
  | 617 => 3
  | 619 => 11
  | 620 => 37
  | 622 => 5
  | 623 => 5
  | 625 => 3
  | 626 => 5
  | 653 => 3
  | 655 => 5
  | 656 => 3
  | 658 => 3
  | 659 => 17
  | 661 => 3
  | 662 => 3
  | 664 => 3
  | 665 => 3
  | 667 => 5
  | 668 => 3
  | 674 => 863
  | 676 => 5
  | 677 => 131
  | 679 => 5
  | 680 => 139
  | 682 => 11
  | 683 => 43
  | 685 => 5
  | 686 => 5
  | 688 => 5
  | _ => 1

private def data : Case := ⟨3974213,3814373,[3814373],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 3974213 p) (b : p≤3814373) :
    p ∈ [3814373] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_3814373 : RepresentsWith 3974213 3814373 := by
  refine ⟨by decide +kernel,by decide +kernel,22,14,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 22).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 3814373+(fibPair 22).1+(fibPair 14).1^2=3974213 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 3974213 p ∧ p≤3814373) ↔ p∈[3814373] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst p
    exact ⟨witness_3814373,by decide⟩

/-- Any budget valid for 1 distinct residual on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 5≤n → n≤4004000 →
      ∃ p : ℕ, RepresentsWith n p ∧ p≤K) : 3814373≤K := by
  by_contra! bad
  obtain ⟨p,hp,bp⟩ := all 3974213 (by decide) (by decide)
  have mp := only_these hp (show p≤3814373 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget4004000Rank1
