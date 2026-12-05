namespace Fleet661

/-- The tags are chosen so every prime divisor exceeds twice the number of tags. -/
def primorialSplitTag (r i : ℕ) : ℕ :=
  ((primorial (2*r)) * (i+1))^2 + 1

lemma primorialSplitTag_cast {r i p : ℕ} (hd : p ∣ primorialSplitTag r i) :
    (((primorial (2*r)) : ZMod p) * ((i+1 : ℕ) : ZMod p))^2 + 1 = 0 := by
  calc
    _ = Nat.castRingHom (ZMod p) (((primorial (2*r)) * (i+1))^2+1) := by
      rw [map_add, map_pow, map_mul, map_one]
      rfl
    _ = 0 := (CharP.cast_eq_zero_iff (ZMod p) p (primorialSplitTag r i)).mpr hd

lemma primorialSplitTag_large_prime {r i p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ primorialSplitTag r i) : 2*r < p := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := primorialSplitTag_cast hd
  by_contra! hle
  have hf := (ZMod.natCast_eq_zero_iff (primorial (2*r)) p).2 (hp.dvd_primorial_iff.mpr hle)
  simp only [hf, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add] at hz
  exact one_ne_zero hz

lemma primorialSplitTag_prime_mod_four {r i p : ℕ} (hi : i < r) (hp : Nat.Prime p)
    (hd : p ∣ primorialSplitTag r i) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := primorialSplitTag_cast hd
  have hneg : IsSquare (-1 : ZMod p) := by
    refine ⟨((primorial (2*r)) : ZMod p) * ((i+1 : ℕ) : ZMod p), ?_⟩
    linear_combination -hz
  have h3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hneg
  have hlarge := primorialSplitTag_large_prime hp hd
  have h2 : p ≠ 2 := by omega
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr h2
  omega

lemma primorialSplitTag_common_prime {r i j p : ℕ} (hi : i < r) (hj : j < r)
    (hp : Nat.Prime p) (hdi : p ∣ primorialSplitTag r i) (hdj : p ∣ primorialSplitTag r j) :
    i = j := by
  let : Fact p.Prime := ⟨hp⟩
  let u : ZMod p := ((i+1 : ℕ) : ZMod p)
  let v : ZMod p := ((j+1 : ℕ) : ZMod p)
  let b : ZMod p := ((primorial (2*r)) : ZMod p)
  have hui : (b*u)^2+1=0 := primorialSplitTag_cast hdi
  have hvj : (b*v)^2+1=0 := primorialSplitTag_cast hdj
  have hb : b ≠ 0 := by
    intro he
    rw [he, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add] at hui
    exact one_ne_zero hui
  have hbig := primorialSplitTag_large_prime hp hdi
  have hfac : b^2 * ((u-v)*(u+v)) = 0 := by linear_combination hui - hvj
  obtain hminus | hplus := mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hb))
  · have heq : ((i+1 : ℕ) : ZMod p) = ((j+1 : ℕ) : ZMod p) := sub_eq_zero.mp hminus
    have hh := (ZMod.natCast_eq_natCast_iff' (i+1) (j+1) p).mp heq
    rw [Nat.mod_eq_of_lt (show i+1 < p by omega),
      Nat.mod_eq_of_lt (show j+1 < p by omega)] at hh
    omega
  · have hz : (((i+1) + (j+1) : ℕ) : ZMod p) = 0 := by
      change ((i+1 : ℕ) : ZMod p) + ((j+1 : ℕ) : ZMod p) = 0 at hplus
      rw [Nat.cast_add]
      exact hplus
    have hdiv := (ZMod.natCast_eq_zero_iff _ p).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < i+1+(j+1))
      (by omega : i+1+(j+1) < p) hdiv).elim

/-- Construct r distinct split primes, individually and multiplicatively bounded,
using the tags 1+(i primorial(2r))². -/
theorem exists_bounded_splitPrime_family (r : ℕ) :
    ∃ P : Finset ℕ, P.card = r ∧
      (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 1 ∧ 2*r < p ∧
        p ≤ ((4^(2*r))*r)^2+1) ∧
      (∏ p ∈ P, p) ≤ (((4^(2*r))*r)^2+1)^r := by
  classical
  let f : ℕ → ℕ := fun i => (primorialSplitTag r i).minFac
  let P := (Finset.range r).image f
  have htag (i : ℕ) : 1 < primorialSplitTag r i := by
    unfold primorialSplitTag
    have hp : 0 < (primorial (2*r)) * (i+1) := Nat.mul_pos (primorial_pos _) (by omega)
    have hs := Nat.pow_pos hp (n := 2)
    omega
  have hprime (i : ℕ) : Nat.Prime (f i) := Nat.minFac_prime (ne_of_gt (htag i))
  have hdvd (i : ℕ) : f i ∣ primorialSplitTag r i := Nat.minFac_dvd _
  have hc : P.card = r := by
    change ((Finset.range r).image f).card = r
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    exact primorialSplitTag_common_prime (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (hprime i) (hdvd i) (by rw [heq]; exact hdvd j)
  have hspec : ∀ p ∈ P, Nat.Prime p ∧ p % 4 = 1 ∧ 2*r < p ∧
      p ≤ ((4^(2*r))*r)^2+1 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hir := Finset.mem_range.mp hi
    have hfac : primorial (2*r) * (i+1) ≤ 4^(2*r)*r :=
      Nat.mul_le_mul (primorial_le_four_pow _) (by omega)
    have hle : primorialSplitTag r i ≤ ((4^(2*r))*r)^2+1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_left hfac 2) 1
    exact ⟨hprime i, primorialSplitTag_prime_mod_four hir (hprime i) (hdvd i),
      primorialSplitTag_large_prime (hprime i) (hdvd i),
      (Nat.minFac_le (Nat.zero_lt_one.trans (htag i))).trans hle⟩
  refine ⟨P,hc,hspec,?_⟩
  calc
    (∏ p ∈ P, p) ≤ ∏ _p ∈ P, (((4^(2*r))*r)^2+1) :=
      Finset.prod_le_prod' (fun p hp => (hspec p hp).2.2.2)
    _ = (((4^(2*r))*r)^2+1)^r := by rw [Finset.prod_const, hc]

end Fleet661

namespace Fleet661

/-- A finite lower bound for the loss from replacing the factors 2p by 2p−1.
The estimate keeps the factor 2^r to within an absolute factor. -/
lemma large_split_factors_product_lower (P : Finset ℕ) (r : ℕ)
    (hr : 0 < r) (hcard : P.card = r) (hp : ∀ p ∈ P, 2*r < p) :
    3 * 2^r * (∏ p ∈ P, p) ≤ 4 * (∏ p ∈ P, (2*p - 1)) := by
  classical
  have claim (S : Finset ℕ) (hS : ∀ p ∈ S, 2*r < p) :
      (4*(r : ℝ) - S.card) * (∏ p ∈ S, (2*(p : ℝ))) ≤
        4*(r : ℝ) * (∏ p ∈ S, (2*(p : ℝ)-1)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hps ih =>
      have hpl := hS p (Finset.mem_insert_self p S)
      have hpl' : 2*(r : ℝ) < (p : ℝ) := by exact_mod_cast hpl
      have hs' := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have h1 := mul_le_mul_of_nonneg_right hs' (show 0 ≤ 2*(p : ℝ)-1 by
        have hpo : 1 ≤ p := by omega
        have hpo' : (1 : ℝ) ≤ p := by exact_mod_cast hpo
        linarith)
      have hcoeff : (4*(r : ℝ) - ((S.card : ℝ)+1))*(2*(p : ℝ)) ≤
          (4*(r : ℝ) - S.card)*(2*(p : ℝ)-1) := by
        nlinarith [show 0 ≤ (S.card : ℝ) by positivity]
      have hprod : 0 ≤ ∏ q ∈ S, (2*(q : ℝ)) :=
        Finset.prod_nonneg fun q _ => by positivity
      have h2 := mul_le_mul_of_nonneg_right hcoeff hprod
      rw [Finset.card_insert_of_notMem hps, Finset.prod_insert hps, Finset.prod_insert hps]
      push_cast
      nlinarith only [h1, h2]
  have hc := claim P hp
  rw [hcard] at hc
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc' : 3*(∏ p ∈ P, (2*(p : ℝ))) ≤ 4*(∏ p ∈ P, (2*(p : ℝ)-1)) := by
    by_contra! hstrict
    have hbad := mul_lt_mul_of_pos_left hstrict hr'
    nlinarith only [hc, hbad]
  have hcast : (∏ p ∈ P, (2*(p : ℝ)-1)) = ∏ p ∈ P, ((2*p - 1 : ℕ) : ℝ) := by
    apply Finset.prod_congr rfl
    intro p hpP
    have hp0 := hp p hpP
    simp only [Nat.cast_sub (show 1 ≤ 2*p by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, hcast] at hc'
  have hnat : 3*(2^r*(∏ p ∈ P, p)) ≤ 4*(∏ p ∈ P, (2*p-1)) := by
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using hc'
  simpa only [mul_assoc] using hnat

end Fleet661
