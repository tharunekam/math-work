namespace OMA.A093811Tail
open Finset

/-- The exact weighted mass of the three rounded mantissa groups used by W155. -/
def decadeNumerator (y : ℕ) : ℕ :=
  weightedHeads y 1 10 (firstCut y) +
  weightedHeads y 2 (firstCut y) (secondCut y) +
  weightedHeads y 3 (secondCut y) 100

/-- Export W155's inequality immediately before its relaxation to 13/2. -/
theorem decade_numerator_bound {K n d y : ℕ} (hK : 2≤K) (hd : 2≤d) (hdK : d≤K-5)
    (hyl : 10≤y) (hyu : y≤99) (hnlo : y*10^(K-2) ≤ n) (hnhi : n < (y+1)*10^(K-2)) :
    (45^2*9^3)*9^d*(∑ v∈cofactorGroup n d 10 100, weight v) ≤
      (9^K*5^d)*decadeNumerator y := by
  let i : Fin 90 := ⟨y-10,by omega⟩
  have test : mantissaTest y = true := by
    have eq : 10+i.val=y := by dsimp [i]; omega
    rw [←eq]
    exact finite_certificate i
  unfold mantissaTest at test
  simp only [decide_eq_true_eq] at test
  obtain ⟨h10,h12,h100,hsq1,hsq2,hsq3,hu1,hu2,hu3,_⟩ := test
  let G := fun l u => ∑ v∈cofactorGroup n d l u, weight v
  let C : ℕ := 45^2*9^3
  have hrow (c l u : ℕ) (hc1 : 1≤c) (hc3 : c≤3) (hl : 10≤l) (hlu : l≤u)
      (hu : u≤100) (hcut : u*u≤10^c*y) (hend : headHi y c l<100000) :
      C*9^d*G l u ≤ (9^K*5^d)*weightedHeads y c l u := by
    rcases lt_or_eq_of_le hlu with strict | rfl
    · rw [weightedHeads_spec y c l u strict hend]
      simpa only [C,G,Nat.mul_assoc] using
        group_estimate hK hd hdK hc1 hc3 hl strict hu hyl hnlo hnhi hcut
    · have emp : cofactorGroup n d l l = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨_, hlow, hhigh⟩ := Finset.mem_filter.mp hv
        exact (Nat.not_lt_of_ge hlow) hhigh
      simp [G,emp,weightedHeads]
  let a := firstCut y
  let b := secondCut y
  have row1 := hrow 1 10 a (by decide) (by decide) (by decide) h10 (h12.trans h100) hsq1 hu1
  have row2 := hrow 2 a b (by decide) (by decide) h10 h12 h100 hsq2 hu2
  have row3 := hrow 3 b 100 (by decide) (by decide) (h10.trans h12) h100 (by decide) hsq3 hu3
  have sumBound := Nat.add_le_add (Nat.add_le_add row1 row2) row3
  simp only [←Nat.mul_add] at sumBound
  have split : G 10 100 = G 10 a + G a b + G b 100 := three_groups n d a b h10 h12 h100
  change C*9^d*G 10 100 ≤ (9^K*5^d)*(weightedHeads y 1 10 a +
    weightedHeads y 2 a b + weightedHeads y 3 b 100)
  rw [split]
  exact sumBound

/-- The finite small-cofactor band equals the low head plus consecutive complete decades. -/
theorem cofactor_head_partition (n d : ℕ) (hd : 1 ≤ d) (hd9 : d ≤ 9) :
    (∑ q ∈ n.divisors.filter (fun q => q < 10^9), weight (n/q)) =
      (∑ q ∈ n.divisors.filter (fun q => q < 10^d), weight (n/q)) +
      ∑ j ∈ range (9-d), ∑ v ∈ cofactorGroup n (d+j) 10 100, weight v := by
  have atCut (j : ℕ) :
      (∑ q ∈ n.divisors.filter (fun q => q < 10^j), weight (n/q)) + decadeTail n j =
        ∑ q ∈ n.divisors, weight (n/q) := by
    have split := sum_filter_add_sum_filter_not n.divisors (fun q => q < (10:ℕ)^j)
      (fun q => weight (n/q))
    simp only [not_lt] at split
    rw [cofactor_pullback n (10^j) weight] at split
    exact split
  have low := atCut d
  have high := atCut 9
  have partition := decadeTail_range n d (9-d) hd
  rw [show d + (9-d) = 9 by omega] at partition
  omega

end OMA.A093811Tail
