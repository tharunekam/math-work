import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget4004000Rank3

private def divisor : ℕ → ℕ
  | 57 => 7
  | 76 => 547
  | 77 => 31
  | 79 => 7
  | 80 => 23
  | 99 => 3
  | 120 => 29
  | 139 => 5
  | 140 => 5
  | 142 => 5
  | 143 => 5
  | 162 => 13
  | 183 => 3
  | 202 => 17
  | 203 => 337
  | 205 => 3
  | 206 => 211
  | 225 => 17
  | 246 => 11
  | 265 => 3
  | 266 => 3
  | 268 => 23
  | 269 => 3
  | 309 => 5
  | 328 => 37
  | 329 => 7
  | 331 => 3
  | 332 => 7
  | 351 => 3
  | 372 => 5
  | 391 => 17
  | 392 => 7
  | 394 => 3
  | 395 => 7
  | 414 => 11
  | 435 => 3
  | 454 => 7
  | 455 => 23
  | 457 => 13
  | 474 => 5
  | 477 => 7
  | 489 => 17
  | 492 => 37
  | 495 => 3
  | 498 => 5
  | 506 => 3
  | 508 => 5
  | 509 => 3
  | 511 => 3
  | 512 => 11
  | 514 => 3
  | 515 => 3
  | 517 => 3
  | 518 => 3
  | 520 => 5
  | 521 => 3
  | 528 => 17
  | 531 => 13
  | 534 => 13
  | 537 => 3
  | 540 => 17
  | 549 => 5
  | 552 => 5
  | 555 => 883
  | 558 => 3
  | 561 => 241
  | 569 => 191
  | 571 => 5
  | 572 => 7
  | 574 => 5
  | 575 => 271
  | 577 => 23
  | 578 => 7
  | 580 => 5
  | 581 => 5
  | 583 => 5
  | 584 => 5
  | 591 => 3
  | 594 => 3
  | 597 => 3
  | 600 => 5
  | 603 => 3
  | 612 => 19
  | 615 => 211
  | 618 => 643
  | 621 => 1237
  | 624 => 11
  | 632 => 127
  | 634 => 47
  | 635 => 19
  | 637 => 11
  | 638 => 17
  | 640 => 17
  | 641 => 17
  | 643 => 11
  | 644 => 13
  | 646 => 79
  | 647 => 11
  | 654 => 29
  | 657 => 7
  | 660 => 7
  | 663 => 3
  | 666 => 7
  | 675 => 3
  | 678 => 3
  | 681 => 3
  | 684 => 7
  | 687 => 3
  | 695 => 7
  | 697 => 3
  | 698 => 31
  | 700 => 5
  | 701 => 3
  | 703 => 7
  | 704 => 281
  | 706 => 5
  | 707 => 5
  | _ => 1

private def data : Case := ⟨3999802,3971141,[1438447,3627469,3971141],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 3999802 p) (b : p≤3971141) :
    p ∈ [1438447,3627469,3971141] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_1438447 : RepresentsWith 3999802 1438447 := by
  refine ⟨by decide +kernel,by decide +kernel,21,17,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 21).1 ∨ Odd (fibPair 17).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 1438447+(fibPair 21).1+(fibPair 17).1^2=3999802 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_3627469 : RepresentsWith 3999802 3627469 := by
  refine ⟨by decide +kernel,by decide +kernel,13,15,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 13).1 ∨ Odd (fibPair 15).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 3627469+(fibPair 13).1+(fibPair 15).1^2=3999802 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_3971141 : RepresentsWith 3999802 3971141 := by
  refine ⟨by decide +kernel,by decide +kernel,23,3,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 23).1 ∨ Odd (fibPair 3).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 3971141+(fibPair 23).1+(fibPair 3).1^2=3999802 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 3999802 p ∧ p≤3971141) ↔ p∈[1438447,3627469,3971141] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨witness_1438447,by decide⟩
    · exact ⟨witness_3627469,by decide⟩
    · exact ⟨witness_3971141,by decide⟩

/-- Any budget valid for 3 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤4004000 →
      ∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K ∧ RepresentsWith n r ∧ r≤K) : 3971141≤K := by
  by_contra! bad
  obtain ⟨p,q,r,pq,pr,qr,hp,bp,hq,bq,hr,br⟩ := all 3999802 (by decide) (by decide)
  have mp := only_these hp (show p≤3971141 by omega)
  have mq := only_these hq (show q≤3971141 by omega)
  have mr := only_these hr (show r≤3971141 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq mr
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget4004000Rank3
