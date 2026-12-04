import ProtectedCoinMasks

namespace IndependentCoins489584.Corridor

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinPredecessor489584

/-- A failed descending mask has a first failed digit. It yields a whole ray
    whose start, rank and dyadic exponent are bounded by the original mask.
    No exclusion of low-rank rays is assumed in this direction. -/
theorem failed_descending_mask_ray {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    {k : ℕ} (hpows : ∀ i ≤ k, 2^i ∈ S)
    (es : List ℕ) (x q : ℕ) (hx : 2^k ≤ x) (hq : 1 ≤ q)
    (hcard : (R x).card = q) (hsort : es.Pairwise (· > ·))
    (hbound : ∀ e ∈ es, e + q ≤ k)
    (habs : ∀ e ∈ es, 2^e ∉ R x)
    (hfail : R (x + (es.map (fun e => 2^e)).sum) ≠
      R x + (↑(es.map (fun e => 2^e)) : Multiset ℕ)) :
    ∃ y e q' : ℕ, x ≤ y ∧
      y + 2^e ≤ x + (es.map (fun e => 2^e)).sum ∧
      e ∈ es ∧ q ≤ q' ∧ q' < q + es.length ∧ e + q' ≤ k ∧
      ∀ t : ℕ, (R (y + 2^e + t * 2^e)).card ≤ q' := by
  induction es generalizing x q with
  | nil => simp at hfail
  | cons e es ih =>
    have hparts := List.pairwise_cons.mp hsort
    have hscale : e + q ≤ k := hbound e (by simp)
    have hne_mem : 2^e ∉ R x := habs e (by simp)
    have hin : 2^e ∈ S := hpows e (by omega)
    have hrep : IsRep S (x + 2^e) (2^e ::ₘ R x) := by
      constructor
      · intro a ha
        rcases Multiset.mem_cons.mp ha with he | hm
        · simpa [he] using hin
        · exact (hR x).1.1 a hm
      · simp [(hR x).1.2, Nat.add_comm]
    by_cases hnext : R (x + 2^e) = 2^e ::ₘ R x
    · have hcard' : (R (x + 2^e)).card = q+1 := by simp [hnext, hcard]
      have hrem : ∀ d ∈ es, d + (q+1) ≤ k := by
        intro d hd
        have hlt := hparts.1 d hd
        omega
      have habs' : ∀ d ∈ es, 2^d ∉ R (x + 2^e) := by
        intro d hd
        have hlt := hparts.1 d hd
        have hne : (2:ℕ)^d ≠ 2^e :=
          ne_of_lt (Nat.pow_lt_pow_right (by decide) hlt)
        have hold := habs d (List.mem_cons_of_mem _ hd)
        simpa [hnext, hne] using hold
      have htail : R (x + 2^e + (es.map (fun d => 2^d)).sum) ≠
          R (x + 2^e) + (↑(es.map (fun d => 2^d)) : Multiset ℕ) := by
        intro heq
        apply hfail
        change R (x + (2^e + (es.map (fun d => 2^d)).sum)) =
          R x + (2^e ::ₘ (↑(es.map (fun d => 2^d)) : Multiset ℕ))
        rw [← Nat.add_assoc, heq, hnext, Multiset.cons_add, Multiset.add_cons]
      obtain ⟨y, d, q', hxy, hend, hdes, hqq, hlen, hdk, hray⟩ :=
        ih (x+2^e) (q+1) (hx.trans (Nat.le_add_right _ _)) (by omega)
          hcard' hparts.2 hrem habs' htail
      refine ⟨y, d, q', ?_, ?_, List.mem_cons_of_mem _ hdes, ?_, ?_, hdk, hray⟩
      · exact (Nat.le_add_right x (2^e)).trans hxy
      · simpa [List.map_cons, List.sum_cons, Nat.add_assoc] using hend
      · omega
      · simp only [List.length_cons]
        omega
    · have hstep : (R (x + 2^e)).card ≤ q := by
        have hupper := (hR (x + 2^e)).2 (2^e ::ₘ R x) hrep
        simp only [Multiset.card_cons, hcard] at hupper
        by_contra! hlarge
        have hlen : (R (x + 2^e)).card = q+1 := by omega
        apply hnext
        apply shortest_unique hu (hR _)
        refine ⟨hrep, fun T hT => ?_⟩
        have hmin := (hR (x + 2^e)).2 T hT
        rw [Multiset.card_cons, hcard]
        omega
      have hchain (i : ℕ) (hi : i ≤ q) : 2^i * 2^e ∈ S := by
        rw [← pow_add]
        apply hpows
        omega
      have hroom : 2^q * 2^e ≤ x := by
        rw [← pow_add]
        exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hx
      refine ⟨x, e, q, le_rfl, ?_, by simp, le_rfl, ?_, hscale, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        omega
      · simp only [List.length_cons]
        omega
      · exact rank_step_ray hu R hR x (2^e) q (by positivity) hq hcard
          hchain hroom hne_mem hstep

end IndependentCoins489584.Corridor

#print axioms IndependentCoins489584.Corridor.failed_descending_mask_ray
