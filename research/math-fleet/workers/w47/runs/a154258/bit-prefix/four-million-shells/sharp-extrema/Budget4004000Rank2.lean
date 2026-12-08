import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget4004000Rank2

private def divisor : ℕ → ℕ
  | 56 => 11
  | 58 => 3
  | 59 => 113
  | 98 => 3
  | 100 => 43
  | 101 => 3
  | 119 => 5
  | 121 => 5
  | 122 => 5
  | 161 => 7
  | 163 => 3
  | 164 => 7
  | 181 => 3
  | 182 => 3
  | 184 => 7
  | 185 => 3
  | 223 => 5
  | 224 => 5
  | 226 => 3
  | 227 => 5
  | 244 => 17
  | 245 => 11
  | 247 => 11
  | 248 => 79
  | 286 => 29
  | 287 => 419
  | 289 => 29
  | 290 => 31
  | 307 => 23
  | 308 => 7
  | 310 => 491
  | 311 => 7
  | 349 => 3
  | 350 => 3
  | 352 => 7
  | 353 => 3
  | 370 => 31
  | 371 => 19
  | 373 => 3
  | 374 => 23
  | 412 => 109
  | 413 => 11
  | 415 => 11
  | 416 => 277
  | 433 => 3
  | 434 => 3
  | 436 => 5
  | 437 => 3
  | 475 => 937
  | 476 => 11
  | 478 => 11
  | 479 => 37
  | 496 => 181
  | 497 => 7
  | 499 => 3
  | 500 => 7
  | 527 => 7
  | 529 => 3
  | 530 => 17
  | 532 => 5
  | 533 => 3
  | 535 => 7
  | 536 => 181
  | 538 => 5
  | 539 => 5
  | 541 => 3
  | 542 => 5
  | 548 => 5
  | 550 => 3
  | 551 => 179
  | 553 => 7
  | 554 => 3
  | 556 => 7
  | 557 => 5
  | 560 => 7
  | 562 => 3
  | 563 => 7
  | 590 => 3
  | 592 => 43
  | 593 => 3
  | 595 => 3
  | 596 => 17
  | 598 => 3
  | 599 => 3
  | 601 => 3
  | 602 => 3
  | 604 => 31
  | 605 => 3
  | 611 => 29
  | 613 => 11
  | 614 => 5
  | 616 => 17
  | 617 => 17
  | 619 => 5
  | 620 => 17
  | 622 => 29
  | 623 => 11
  | 625 => 11
  | 626 => 569
  | 653 => 137
  | 655 => 3
  | 656 => 5
  | 658 => 23
  | 659 => 3
  | 661 => 5
  | 662 => 131
  | 664 => 733
  | 665 => 11
  | 667 => 3
  | 668 => 23
  | 674 => 3
  | 676 => 11
  | 677 => 3
  | 679 => 3
  | 680 => 7
  | 682 => 3
  | 683 => 3
  | 685 => 3
  | 686 => 3
  | 688 => 7
  | _ => 1

private def data : Case := ⟨3985849,3931547,[3810167,3931547],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 3985849 p) (b : p≤3931547) :
    p ∈ [3810167,3931547] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_3810167 : RepresentsWith 3985849 3810167 := by
  refine ⟨by decide +kernel,by decide +kernel,26,13,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 26).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 3810167+(fibPair 26).1+(fibPair 13).1^2=3985849 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_3931547 : RepresentsWith 3985849 3931547 := by
  refine ⟨by decide +kernel,by decide +kernel,7,13,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 7).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 3931547+(fibPair 7).1+(fibPair 13).1^2=3985849 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 3985849 p ∧ p≤3931547) ↔ p∈[3810167,3931547] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨witness_3810167,by decide⟩
    · exact ⟨witness_3931547,by decide⟩

/-- Any budget valid for 2 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤4004000 →
      ∃ p q : ℕ, p≠q ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K) : 3931547≤K := by
  by_contra! bad
  obtain ⟨p,q,pq,hp,bp,hq,bq⟩ := all 3985849 (by decide) (by decide)
  have mp := only_these hp (show p≤3931547 by omega)
  have mq := only_these hq (show q≤3931547 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget4004000Rank2
