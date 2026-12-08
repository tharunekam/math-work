import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget2000000Rank3

private def divisor : ℕ → ℕ
  | 57 => 3
  | 76 => 37
  | 77 => 277
  | 79 => 3
  | 99 => 5
  | 120 => 17
  | 140 => 47
  | 142 => 3
  | 162 => 3
  | 183 => 37
  | 202 => 3
  | 203 => 3
  | 205 => 5
  | 222 => 23
  | 225 => 3
  | 243 => 3
  | 246 => 11
  | 265 => 5
  | 266 => 5
  | 268 => 5
  | 285 => 3
  | 288 => 5
  | 306 => 3
  | 328 => 3
  | 329 => 3
  | 331 => 13
  | 348 => 5
  | 351 => 13
  | 369 => 5
  | 372 => 3
  | 391 => 3
  | 392 => 3
  | 394 => 5
  | 411 => 3
  | 414 => 11
  | 432 => 311
  | 435 => 7
  | 454 => 139
  | 455 => 13
  | 457 => 3
  | 474 => 3
  | 477 => 11
  | 486 => 3
  | 489 => 3
  | 492 => 3
  | 495 => 5
  | 498 => 3
  | 506 => 11
  | 508 => 97
  | 509 => 5
  | 511 => 937
  | 512 => 11
  | 514 => 5
  | 515 => 7
  | 517 => 7
  | 518 => 31
  | 520 => 31
  | 528 => 3
  | 531 => 3
  | 534 => 3
  | 537 => 461
  | 540 => 3
  | 549 => 3
  | 552 => 3
  | 555 => 3
  | 558 => 13
  | 561 => 3
  | 569 => 23
  | 571 => 3
  | 572 => 5
  | 574 => 1117
  | 575 => 3
  | 577 => 5
  | 578 => 29
  | 580 => 19
  | 581 => 17
  | 583 => 3
  | 591 => 19
  | 594 => 17
  | 597 => 89
  | 600 => 17
  | 603 => 19
  | 612 => 5
  | 615 => 5
  | 618 => 13
  | 621 => 3
  | 624 => 11
  | 632 => 347
  | 634 => 3
  | 635 => 13
  | 637 => 11
  | 638 => 3
  | 640 => 37
  | 641 => 29
  | 643 => 11
  | 644 => 41
  | 646 => 3
  | 654 => 3
  | 657 => 3
  | 660 => 3
  | 663 => 193
  | 666 => 3
  | _ => 1

private def data : Case := ⟨1998308,1977551,[1625831,1944011,1977551],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 1998308 p) (b : p≤1977551) :
    p ∈ [1625831,1944011,1977551] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_1625831 : RepresentsWith 1998308 1625831 := by
  refine ⟨by decide +kernel,by decide +kernel,14,15,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 14).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 1625831+(fibPair 14).1+(fibPair 15).1^2=1998308 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_1944011 : RepresentsWith 1998308 1944011 := by
  refine ⟨by decide +kernel,by decide +kernel,6,13,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 6).1 ∨ Odd (fibPair 13).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 1944011+(fibPair 6).1+(fibPair 13).1^2=1998308 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_1977551 : RepresentsWith 1998308 1977551 := by
  refine ⟨by decide +kernel,by decide +kernel,8,12,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 8).1 ∨ Odd (fibPair 12).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 1977551+(fibPair 8).1+(fibPair 12).1^2=1998308 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 1998308 p ∧ p≤1977551) ↔ p∈[1625831,1944011,1977551] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨witness_1625831,by decide⟩
    · exact ⟨witness_1944011,by decide⟩
    · exact ⟨witness_1977551,by decide⟩

/-- Any budget valid for 3 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤2000000 →
      ∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K ∧ RepresentsWith n r ∧ r≤K) : 1977551≤K := by
  by_contra! bad
  obtain ⟨p,q,r,pq,pr,qr,hp,bp,hq,bq,hr,br⟩ := all 1998308 (by decide) (by decide)
  have mp := only_these hp (show p≤1977551 by omega)
  have mq := only_these hq (show q≤1977551 by omega)
  have mr := only_these hr (show r≤1977551 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq mr
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget2000000Rank3
