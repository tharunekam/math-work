import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget8000000Rank2

private def divisor : ℕ → ℕ
  | 56 => 3
  | 58 => 7
  | 59 => 3
  | 98 => 5
  | 100 => 5
  | 101 => 5
  | 119 => 11
  | 121 => 3
  | 122 => 1231
  | 161 => 3
  | 163 => 5
  | 164 => 3
  | 182 => 7
  | 184 => 107
  | 185 => 7
  | 224 => 3
  | 226 => 463
  | 227 => 3
  | 245 => 149
  | 247 => 3
  | 248 => 13
  | 287 => 5
  | 289 => 3
  | 290 => 5
  | 308 => 73
  | 310 => 3
  | 311 => 1217
  | 350 => 7
  | 352 => 2311
  | 353 => 7
  | 371 => 3
  | 373 => 7
  | 374 => 3
  | 413 => 79
  | 415 => 3
  | 416 => 17
  | 434 => 113
  | 436 => 17
  | 437 => 17
  | 476 => 37
  | 478 => 3
  | 479 => 523
  | 496 => 3
  | 497 => 3
  | 499 => 23
  | 500 => 3
  | 527 => 3
  | 529 => 7
  | 530 => 3
  | 532 => 3
  | 533 => 23
  | 535 => 3
  | 536 => 3
  | 538 => 3
  | 539 => 3
  | 541 => 11
  | 542 => 3
  | 548 => 3
  | 550 => 5
  | 551 => 3
  | 553 => 3
  | 554 => 23
  | 556 => 3
  | 557 => 3
  | 559 => 3
  | 560 => 3
  | 562 => 5
  | 563 => 3
  | 590 => 5
  | 593 => 7
  | 595 => 11
  | 596 => 5
  | 598 => 67
  | 599 => 5
  | 601 => 7
  | 602 => 79
  | 604 => 107
  | 605 => 11
  | 611 => 13
  | 613 => 3
  | 614 => 31
  | 616 => 23
  | 617 => 3
  | 619 => 1907
  | 620 => 599
  | 622 => 13
  | 623 => 31
  | 625 => 3
  | 626 => 23
  | 653 => 3
  | 655 => 43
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
  | 676 => 127
  | 677 => 13
  | 679 => 7
  | 680 => 13
  | 682 => 7
  | 683 => 97
  | 685 => 1451
  | 686 => 7
  | 688 => 31
  | 689 => 7
  | 716 => 3
  | 718 => 277
  | 719 => 3
  | 721 => 3
  | 722 => 7
  | 724 => 3
  | 725 => 3
  | 727 => 3
  | 728 => 3
  | 730 => 7
  | _ => 1

private def data : Case := ⟨7933577,7861577,[7615757,7861577],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 7933577 p) (b : p≤7861577) :
    p ∈ [7615757,7861577] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_7615757 : RepresentsWith 7933577 7615757 := by
  refine ⟨by decide +kernel,by decide +kernel,28,4,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 28).1 ∨ Odd (fibPair 4).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 7615757+(fibPair 28).1+(fibPair 4).1^2=7933577 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_7861577 : RepresentsWith 7933577 7861577 := by
  refine ⟨by decide +kernel,by decide +kernel,22,13,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 22).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 7861577+(fibPair 22).1+(fibPair 13).1^2=7933577 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 7933577 p ∧ p≤7861577) ↔ p∈[7615757,7861577] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨witness_7615757,by decide⟩
    · exact ⟨witness_7861577,by decide⟩

/-- Any budget valid for 2 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤8000000 →
      ∃ p q : ℕ, p≠q ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K) : 7861577≤K := by
  by_contra! bad
  obtain ⟨p,q,pq,hp,bp,hq,bq⟩ := all 7933577 (by decide) (by decide)
  have mp := only_these hp (show p≤7861577 by omega)
  have mq := only_these hq (show q≤7861577 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget8000000Rank2
