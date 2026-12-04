/- Append to ProfileCore. The subsequence and the translation distance are
constructed from the actual integer shortest-payment lengths. -/
namespace OMA.CoinProfileFromPayments489584

open Filter Topology OMA.S_mo_489584 OMA.CoinMaximum489584
open OMA.CoinFiniteKernel489584 OMA.CoinPeriodProfile489584
open OMA.CoinProfileAssembly489584 OMA.CoinProfileEndpoints489584
open OMA.CoinCesaro489584 OMA.CoinCesaroBudget489584

theorem rareFailures_of_zero_distance (f : ℕ → ℕ) (p : ℕ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hz : Tendsto (fun j => averagedDistance (fun n => (f n : ℝ)) (φ j) 0 p)
      atTop (𝓝 0)) : RareFailures f p := by
  apply rareFailures_of_small_sums
  intro B hB
  let a := fun j : ℕ =>
    (∑ n ∈ Finset.range (φ j), |(f (n+p) : ℝ) - (f n : ℝ)|) / (φ j : ℝ)
  have hzero : Tendsto a atTop (𝓝 0) := by
    simpa only [a, averagedDistance, average, Nat.add_zero, abs_sub_comm] using hz
  have hscaled : Tendsto (fun j => (2*(B:ℝ))*a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hzero.const_mul (2*(B:ℝ))
  have hlt : ∀ᶠ j in atTop, (2*(B:ℝ))*a j < 1 :=
    (tendsto_order.1 hscaled).2 1 zero_lt_one
  have hge : ∀ᶠ j in atTop, 2*B ≤ φ j :=
    hφ.tendsto_atTop.eventually (eventually_ge_atTop (2*B))
  obtain ⟨j, hj, hv⟩ := (hge.and hlt).exists
  have hpos : 0 < (φ j : ℝ) := by exact_mod_cast (show 0 < φ j by omega)
  have hfrac : ((2*(B:ℝ))*
      (∑ n ∈ Finset.range (φ j), |(f (n+p):ℝ)-(f n:ℝ)|)) / (φ j:ℝ) < 1 := by
    simpa only [a, mul_div_assoc] using hv
  exact ⟨φ j, hj, by simpa only [one_mul] using (div_lt_iff₀ hpos).1 hfrac⟩

/-- On the bounded-length branch, the original gap and uniqueness hypotheses
produce the full period and lower-layer progression obstruction. -/
theorem bounded_payments_profile {S : Set ℕ} (hu : UniqueSSR S)
    (hgap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K) :
    ∃ p H : ℕ, 0 < p ∧ 2 ≤ H ∧ (∃ A : ℕ, ∀ s ∈ S, A ≤ s → p ∣ s) ∧
      (∃ A : ℕ, ∀ n ≥ A, (R (p*n)).card ≤ H) ∧
      ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H := by
  have hrank (n : ℕ) : 0 ≤ realRank R n ∧ realRank R n ≤ (K:ℝ) := by
    unfold realRank
    exact ⟨by positivity, by exact_mod_cast hK n⟩
  obtain ⟨d, φ, hφ, hlim, hb⟩ := exists_distance_limits (realRank R) K hrank
  obtain ⟨hrefl, hsymm, htriangle, hshift⟩ :=
    distance_properties_of_limits (realRank R) K hrank d φ hφ hlim
  let D : AdditiveDistance := {
    dist := fun i j => d (i,j)
    nonneg := fun i j => (hb i j).1
    symm := hsymm
    triangle := htriangle
    shift := hshift }
  have hrare (p : ℕ) (hp : D.dist 0 p = 0) :
      RareFailures (fun n => (R n).card) p := by
    change d (0,p) = 0 at hp
    apply rareFailures_of_zero_distance _ p φ hφ
    have h := hlim 0 p
    rw [hp] at h
    have hfun : (fun n : ℕ => ((R n).card : ℝ)) = realRank R := by
      funext n
      rfl
    rw [hfun]
    exact h
  have htail := denomination_distance_tends_to_zero hu R hR K hK d φ hφ hlim
  have hinf := denominations_unbounded_of_bounded_payments R hR K hK
  obtain ⟨p,H,hp,hdiv,⟨A,hA⟩,hprogress⟩ :=
    zero_class_profile hu hinf R hR K hK D hrefl htail hrare
  exact ⟨p,H,hp,height_at_least_two_of_unbounded_gaps hgap R hR p H A hp hA,
    hdiv,⟨A,hA⟩,hprogress⟩

/-- A direct source-level reduction, including the choice of the unique
shortest payments at every amount and the exceptional zero amount. -/
theorem binary_or_profile {S : Set ℕ} (hpos : ∀ a ∈ S, 0 < a)
    (hg : ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a)
    (hgap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c)
    (hu : UniqueSSR S) :
    S = Set.range (fun k : ℕ => 2^k) ∨
    ∃ (R : ℕ → Multiset ℕ) (K p H : ℕ), (∀ n, IsShortest S n (R n)) ∧
      (∀ n, (R n).card ≤ K) ∧ 0 < p ∧ 2 ≤ H ∧
      (∃ A : ℕ, ∀ s ∈ S, A ≤ s → p ∣ s) ∧
      (∃ A : ℕ, ∀ n ≥ A, (R (p*n)).card ≤ H) ∧
      ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H := by
  classical
  have hex (n : ℕ) : ∃ M, IsShortest S n M := by
    cases n with
    | zero => exact ⟨0, by simp [IsShortest, IsRep]⟩
    | succ n =>
      obtain ⟨M, hm, hmin, _⟩ := hu (n+1) (by omega)
      exact ⟨M, hm, hmin⟩
  choose R hR using hex
  rcases binary_or_bounded_shortest_lengths hpos hg hu R hR with hbinary | ⟨K,hK⟩
  · exact Or.inl hbinary
  · obtain ⟨p,H,hp,hH,hdiv,hbound,hprogress⟩ := bounded_payments_profile hu hgap R hR K hK
    exact Or.inr ⟨R,K,p,H,hR,hK,hp,hH,hdiv,hbound,hprogress⟩

end OMA.CoinProfileFromPayments489584

#print axioms OMA.CoinProfileFromPayments489584.rareFailures_of_zero_distance
#print axioms OMA.CoinProfileFromPayments489584.bounded_payments_profile
#print axioms OMA.CoinProfileFromPayments489584.binary_or_profile
