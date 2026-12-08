import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget2000000Rank2

private def divisor : ℕ → ℕ
  | 57 => 5
  | 76 => 3
  | 77 => 3
  | 79 => 5
  | 99 => 7
  | 120 => 3
  | 139 => 3
  | 140 => 3
  | 142 => 19
  | 162 => 29
  | 183 => 5
  | 202 => 53
  | 203 => 359
  | 205 => 17
  | 225 => 11
  | 246 => 3
  | 265 => 211
  | 266 => 83
  | 268 => 3
  | 288 => 3
  | 309 => 3
  | 328 => 13
  | 329 => 11
  | 331 => 11
  | 351 => 13
  | 372 => 113
  | 391 => 11
  | 392 => 19
  | 394 => 17
  | 414 => 3
  | 435 => 7
  | 454 => 3
  | 455 => 3
  | 457 => 29
  | 477 => 3
  | 495 => 11
  | 498 => 19
  | 506 => 19
  | 508 => 3
  | 509 => 7
  | 511 => 61
  | 512 => 3
  | 514 => 11
  | 515 => 7
  | 517 => 7
  | 518 => 17
  | 520 => 3
  | 528 => 257
  | 531 => 11
  | 534 => 5
  | 537 => 5
  | 549 => 509
  | 552 => 19
  | 555 => 823
  | 558 => 13
  | 561 => 13
  | 569 => 3
  | 571 => 727
  | 572 => 3
  | 574 => 3
  | 575 => 11
  | 577 => 3
  | 578 => 3
  | 580 => 3
  | 581 => 3
  | 583 => 17
  | 591 => 11
  | 594 => 113
  | 597 => 103
  | 600 => 3
  | 603 => 5
  | 612 => 3
  | 615 => 3
  | 618 => 3
  | 621 => 7
  | 624 => 3
  | 632 => 3
  | 634 => 17
  | 635 => 3
  | 637 => 3
  | 638 => 5
  | 640 => 3
  | 641 => 3
  | 643 => 3
  | 644 => 3
  | 646 => 269
  | 654 => 19
  | 657 => 17
  | 660 => 41
  | 663 => 17
  | 666 => 19
  | _ => 1

private def data : Case := ⟨1989936,1951489,[1542811,1951489],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 1989936 p) (b : p≤1951489) :
    p ∈ [1542811,1951489] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_1542811 : RepresentsWith 1989936 1542811 := by
  refine ⟨by decide +kernel,by decide +kernel,25,15,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 25).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 1542811+(fibPair 25).1+(fibPair 15).1^2=1989936 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_1951489 : RepresentsWith 1989936 1951489 := by
  refine ⟨by decide +kernel,by decide +kernel,22,12,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 22).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 1951489+(fibPair 22).1+(fibPair 12).1^2=1989936 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 1989936 p ∧ p≤1951489) ↔ p∈[1542811,1951489] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨witness_1542811,by decide⟩
    · exact ⟨witness_1951489,by decide⟩

/-- Any budget valid for 2 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤2000000 →
      ∃ p q : ℕ, p≠q ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K) : 1951489≤K := by
  by_contra! bad
  obtain ⟨p,q,pq,hp,bp,hq,bq⟩ := all 1989936 (by decide) (by decide)
  have mp := only_these hp (show p≤1951489 by omega)
  have mq := only_these hq (show q≤1951489 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget2000000Rank2
