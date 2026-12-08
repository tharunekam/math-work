import SharpBudgetKernel

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.SharpPrimeBudgets.Budget8000000Rank3

private def divisor : ℕ → ℕ
  | 57 => 37
  | 60 => 17
  | 76 => 3
  | 77 => 3
  | 79 => 11
  | 80 => 3
  | 99 => 197
  | 102 => 23
  | 120 => 3
  | 123 => 3
  | 139 => 3
  | 140 => 3
  | 142 => 13
  | 143 => 3
  | 162 => 7
  | 165 => 7
  | 183 => 13
  | 186 => 11
  | 202 => 13
  | 203 => 7
  | 205 => 13
  | 206 => 7
  | 225 => 5
  | 228 => 7
  | 246 => 3
  | 249 => 3
  | 265 => 2473
  | 266 => 251
  | 268 => 3
  | 269 => 83
  | 288 => 3
  | 291 => 3
  | 309 => 3
  | 312 => 3
  | 328 => 23
  | 329 => 19
  | 332 => 1669
  | 351 => 11
  | 354 => 17
  | 372 => 109
  | 375 => 79
  | 391 => 79
  | 392 => 139
  | 394 => 17
  | 395 => 17
  | 414 => 3
  | 417 => 3
  | 435 => 5
  | 438 => 23
  | 454 => 3
  | 455 => 3
  | 457 => 5
  | 458 => 3
  | 477 => 3
  | 480 => 3
  | 495 => 571
  | 498 => 7
  | 501 => 7
  | 512 => 3
  | 514 => 571
  | 515 => 41
  | 517 => 53
  | 518 => 17
  | 520 => 3
  | 521 => 239
  | 528 => 31
  | 531 => 7
  | 534 => 7
  | 537 => 199
  | 540 => 5
  | 543 => 7
  | 549 => 601
  | 552 => 7
  | 555 => 7
  | 558 => 2099
  | 561 => 7
  | 564 => 7
  | 569 => 3
  | 571 => 7
  | 572 => 3
  | 574 => 3
  | 575 => 29
  | 577 => 3
  | 578 => 3
  | 580 => 3
  | 581 => 3
  | 583 => 11
  | 584 => 3
  | 591 => 5
  | 594 => 5
  | 597 => 11
  | 600 => 3
  | 603 => 53
  | 606 => 11
  | 612 => 3
  | 615 => 3
  | 618 => 3
  | 621 => 5
  | 624 => 3
  | 627 => 3
  | 632 => 3
  | 634 => 17
  | 635 => 3
  | 637 => 3
  | 638 => 29
  | 640 => 3
  | 641 => 3
  | 643 => 3
  | 644 => 3
  | 646 => 83
  | 647 => 3
  | 654 => 853
  | 657 => 17
  | 660 => 5
  | 663 => 5
  | 666 => 193
  | 675 => 17
  | 681 => 5
  | 684 => 3
  | 687 => 17
  | 695 => 163
  | 697 => 11
  | 698 => 71
  | 700 => 17
  | 701 => 17
  | 703 => 17
  | 704 => 13
  | 706 => 23
  | 707 => 11
  | 709 => 11
  | 710 => 13
  | 717 => 167
  | 720 => 107
  | 723 => 953
  | 726 => 13
  | 729 => 13
  | _ => 1

private def data : Case := ⟨7990290,7943753,[5811917,7015511,7943753],divisor⟩

private theorem checked : Checked data := by decide +kernel

/-- Every original odd prime residual in the stated budget is accounted for. -/
theorem only_these {p : ℕ} (h : RepresentsWith 7990290 p) (b : p≤7943753) :
    p ∈ [5811917,7015511,7943753] :=
  complete (c:=data) checked (by decide +kernel) h b

theorem witness_5811917 : RepresentsWith 7990290 5811917 := by
  refine ⟨by decide +kernel,by decide +kernel,32,6,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 32).1 ∨ Odd (fibPair 6).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 5811917+(fibPair 32).1+(fibPair 6).1^2=7990290 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_7015511 : RepresentsWith 7990290 7015511 := by
  refine ⟨by decide +kernel,by decide +kernel,15,16,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 15).1 ∨ Odd (fibPair 16).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 7015511+(fibPair 15).1+(fibPair 16).1^2=7990290 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem witness_7943753 : RepresentsWith 7990290 7943753 := by
  refine ⟨by decide +kernel,by decide +kernel,24,7,by decide,by decide,?_,?_⟩
  · have h : Odd (fibPair 24).1 ∨ Odd (fibPair 7).1 := by decide +kernel
    simpa only [fibPair_eq] using h
  · have h : 7943753+(fibPair 24).1+(fibPair 7).1^2=7990290 := by decide +kernel
    simpa only [fibPair_eq] using h

theorem exact_profile (p : ℕ) :
    (RepresentsWith 7990290 p ∧ p≤7943753) ↔ p∈[5811917,7015511,7943753] := by
  constructor
  · rintro ⟨h,b⟩
    exact only_these h b
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨witness_5811917,by decide⟩
    · exact ⟨witness_7015511,by decide⟩
    · exact ⟨witness_7943753,by decide⟩

/-- Any budget valid for 3 distinct residuals on the whole original prefix must reach this value. -/
theorem necessary_budget {K : ℕ}
    (all : ∀ n : ℕ, 12≤n → n≤8000000 →
      ∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧ RepresentsWith n p ∧ p≤K ∧ RepresentsWith n q ∧ q≤K ∧ RepresentsWith n r ∧ r≤K) : 7943753≤K := by
  by_contra! bad
  obtain ⟨p,q,r,pq,pr,qr,hp,bp,hq,bq,hr,br⟩ := all 7990290 (by decide) (by decide)
  have mp := only_these hp (show p≤7943753 by omega)
  have mq := only_these hq (show q≤7943753 by omega)
  have mr := only_these hr (show r≤7943753 by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq mr
  omega

#print axioms exact_profile
#print axioms necessary_budget
end A154258.SharpPrimeBudgets.Budget8000000Rank3
