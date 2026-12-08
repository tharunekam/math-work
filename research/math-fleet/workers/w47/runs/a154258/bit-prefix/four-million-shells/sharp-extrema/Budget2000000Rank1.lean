import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget2000000Rank1

private def divisor : ℕ → ℕ
  | 58 => 23
  | 100 => 7
  | 121 => 3
  | 163 => 11
  | 184 => 61
  | 226 => 13
  | 247 => 3
  | 287 => 7
  | 289 => 3
  | 308 => 5
  | 310 => 3
  | 350 => 5
  | 352 => 5
  | 371 => 3
  | 373 => 5
  | 413 => 7
  | 415 => 3
  | 434 => 17
  | 436 => 7
  | 476 => 29
  | 478 => 3
  | 497 => 3
  | 499 => 5
  | 539 => 3
  | 541 => 379
  | 559 => 3
  | 560 => 3
  | 562 => 43
  | 590 => 11
  | 592 => 241
  | 593 => 5
  | 595 => 23
  | 596 => 11
  | 598 => 5
  | 599 => 11
  | 601 => 113
  | 602 => 73
  | 604 => 197
  | 611 => 7
  | 613 => 3
  | 614 => 19
  | 616 => 7
  | 617 => 3
  | 619 => 7
  | 620 => 103
  | 622 => 19
  | 623 => 7
  | 625 => 3
  | 653 => 3
  | 655 => 7
  | 656 => 3
  | 658 => 3
  | 659 => 41
  | 661 => 3
  | 662 => 3
  | 664 => 3
  | 665 => 3
  | _ => 1

private def data : Case := ⟨1997831,1855613,[1855613],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 1997831 p) (b : p≤1855613) :
    p ∈ [1855613] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_1855613 : RepresentsWith 1997831 1855613 := by
  refine ⟨by decide +kernel,by decide +kernel,11,14,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 11).1 ∨ Odd (fibPair 14).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 1855613+(fibPair 11).1+(fibPair 14).1^2=1997831 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 1997831 p ∧ p≤1855613) ↔ p∈[1855613] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst p
    exact ⟨witness_1855613,by decide⟩

/-- Any budget valid for 1 distinct residual on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 5≤n → n≤2000000 →
      ∃ p : ℕ, RepresentsWith n p ∧ p≤K) : 1855613≤K := by
  by_contra! bad
  obtain ⟨p,hp,bp⟩ := all 1997831 (by decide) (by decide)
  have mp := only_these hp (show p≤1855613 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget2000000Rank1
