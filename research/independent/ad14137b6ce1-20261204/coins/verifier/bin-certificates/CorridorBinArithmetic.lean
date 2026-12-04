import EndpointBinMoments
import BinaryHammingVolume
import CoinDifferenceBound

/-! ## HammingWindowExtremum -/

namespace IndependentCoins489584.Bins

/-- Hamming weight after truncation to the low l binary coordinates.
    This also gives periodic weights for arbitrary nonnegative inputs. -/
def lowWeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l+1, x => lowWeight l (x/2) + x%2

def lowHit (l q x : ℕ) : ℕ := if lowWeight l x < q then 1 else 0

/-- Count the accepted low words on the consecutive interval [a,a+w). -/
def lowMass (l q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => lowMass l q a w + lowHit l q (a+w)

lemma lowMass_succ (l q a w : ℕ) :
    lowMass l q a (w+1) = lowMass l q a w + lowHit l q (a+w) := rfl

lemma lowHit_even (l q x : ℕ) :
    lowHit (l+1) q (2*x) = lowHit l q x := by
  simp [lowHit, lowWeight]

lemma lowHit_odd (l q x : ℕ) :
    lowHit (l+1) q (2*x+1) = lowHit l (q-1) x := by
  have div : (2*x+1)/2=x := by omega
  have mod : (2*x+1)%2=1 := by omega
  change (if lowWeight l ((2*x+1)/2)+(2*x+1)%2 < q then 1 else 0) = _
  rw [div,mod]
  unfold lowHit
  by_cases h : lowWeight l x < q-1
  · simp [h, show lowWeight l x+1 < q by omega]
  · simp [h, show ¬lowWeight l x+1 < q by omega]

lemma lowHit_mono (l q x : ℕ) : lowHit l (q-1) x ≤ lowHit l q x := by
  unfold lowHit
  split_ifs <;> omega

lemma mass_even_even (l q a w : ℕ) :
    lowMass (l+1) q (2*a) (2*w) = lowMass l q a w + lowMass l (q-1) a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [show 2*(w+1)=2*w+1+1 by omega, lowMass_succ, lowMass_succ, ih,
      show 2*a+(2*w)=2*(a+w) by omega, show 2*a+(2*w+1)=2*(a+w)+1 by omega,
      lowHit_even, lowHit_odd, lowMass_succ, lowMass_succ]
    omega

lemma mass_odd_even (l q a w : ℕ) :
    lowMass (l+1) q (2*a+1) (2*w) = lowMass l q (a+1) w + lowMass l (q-1) a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [show 2*(w+1)=2*w+1+1 by omega, lowMass_succ, lowMass_succ, ih,
      show 2*a+1+(2*w)=2*(a+w)+1 by omega,
      show 2*a+1+(2*w+1)=2*((a+1)+w) by omega, lowHit_odd, lowHit_even,
      lowMass_succ, lowMass_succ]
    omega

lemma mass_even_odd (l q a w : ℕ) :
    lowMass (l+1) q (2*a) (2*w+1) =
      lowMass l q a (w+1) + lowMass l (q-1) a w := by
  rw [lowMass_succ, mass_even_even, show 2*a+(2*w)=2*(a+w) by omega,
    lowHit_even, lowMass_succ]
  omega

lemma mass_odd_odd (l q a w : ℕ) :
    lowMass (l+1) q (2*a+1) (2*w+1) =
      lowMass l q (a+1) w + lowMass l (q-1) a (w+1) := by
  rw [lowMass_succ, mass_odd_even, show 2*a+1+2*w=2*(a+w)+1 by omega,
    lowHit_odd, lowMass_succ]
  omega

lemma lowMass_nilBits (q a w : ℕ) : lowMass 0 q a w = lowMass 0 q 0 w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [lowMass_succ, ih, lowHit, lowWeight] <;> split_ifs <;> rfl

/-- Among all arcs of the same length in the low-l-bit Hamming ball, the arc
    beginning at zero has maximum mass. This holds also for repeated periods. -/
theorem hamming_window_maximal (l q a w : ℕ) :
    lowMass l q a w ≤ lowMass l q 0 w := by
  induction l generalizing q a w with
  | zero => rw [lowMass_nilBits]
  | succ l ih =>
    obtain ⟨A,hA⟩ : ∃ A, a=2*A ∨ a=2*A+1 := ⟨a/2, by omega⟩
    obtain ⟨n,hn⟩ : ∃ n, w=2*n ∨ w=2*n+1 := ⟨w/2, by omega⟩
    rcases hA with rfl|rfl <;> rcases hn with rfl|rfl
    · rw [mass_even_even, show (0:ℕ)=2*0 by rfl, mass_even_even]
      exact Nat.add_le_add (ih _ _ _) (ih _ _ _)
    · rw [mass_even_odd, show (0:ℕ)=2*0 by rfl, mass_even_odd]
      exact Nat.add_le_add (ih _ _ _) (ih _ _ _)
    · rw [mass_odd_even, show (0:ℕ)=2*0 by rfl, mass_even_even]
      exact Nat.add_le_add (ih _ _ _) (ih _ _ _)
    · rw [mass_odd_odd, show (0:ℕ)=2*0 by rfl, mass_even_odd]
      have first := ih q (A+1) n
      have second := ih (q-1) A (n+1)
      rw [lowMass_succ l (q-1) 0 n, Nat.zero_add] at second
      rw [lowMass_succ l q 0 n, Nat.zero_add]
      have hh := lowHit_mono l q n
      omega

end IndependentCoins489584.Bins

#print axioms IndependentCoins489584.Bins.hamming_window_maximal

/-! ## BinPriceChord -/

open Finset
open scoped BigOperators

namespace IndependentCoins489584.Bins

lemma envelope_cast_eq (a p : ℕ) (hp : 0 < p) :
    (priceEnvelope a p : ℤ) = priceScore a p (a ⌈/⌉ p) := by
  have h : 0 ≤ priceScore a p (a ⌈/⌉ p) := by
    simpa [priceScore] using priceScore_le_peak a p 0 hp
  exact Int.toNat_of_nonneg h

/-- Maximizing over integer occupancies produces a convex piecewise-linear
    price. The statement clears its chord denominator in the integers. -/
theorem price_chord (d p a x b : ℕ) (hp : 0 < p) (ax : a ≤ x) (xb : x ≤ b) :
    ((b:ℤ)-a)*(priceEnvelope (d*x) p : ℤ) ≤
      ((b:ℤ)-x)*(priceEnvelope (d*a) p : ℤ) +
      ((x:ℤ)-a)*(priceEnvelope (d*b) p : ℤ) := by
  let k := (d*x) ⌈/⌉ p
  have left : priceScore (d*a) p k ≤ (priceEnvelope (d*a) p : ℤ) := by
    rw [envelope_cast_eq _ _ hp]; exact priceScore_le_peak _ _ _ hp
  have right : priceScore (d*b) p k ≤ (priceEnvelope (d*b) p : ℤ) := by
    rw [envelope_cast_eq _ _ hp]; exact priceScore_le_peak _ _ _ hp
  rw [envelope_cast_eq (d*x) p hp]
  change ((b:ℤ)-a)*priceScore (d*x) p k ≤ _
  calc
    _ = ((b:ℤ)-x)*priceScore (d*a) p k + ((x:ℤ)-a)*priceScore (d*b) p k := by
      unfold priceScore; push_cast; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left left (by omega))
      (mul_le_mul_of_nonneg_left right (by omega))

/-- Compressed chord bound uses only the group size and its sum of bin
    weights. This is the denominator-cleared form of the integer price test. -/
theorem price_chord_sum {ι : Type*} (s : Finset ι) (v : ι → ℕ)
    (d p a b : ℕ) (hp : 0 < p) (hv : ∀ i ∈ s, a ≤ v i ∧ v i ≤ b) :
    ((b:ℤ)-a)*(∑ i ∈ s, (priceEnvelope (d*v i) p : ℤ)) ≤
      ((s.card:ℤ)*b - (∑ i ∈ s, (v i:ℤ)))*(priceEnvelope (d*a) p : ℤ) +
      ((∑ i ∈ s, (v i:ℤ)) - (s.card:ℤ)*a)*(priceEnvelope (d*b) p : ℤ) := by
  calc
    _ = ∑ i ∈ s, ((b:ℤ)-a)*(priceEnvelope (d*v i) p : ℤ) := mul_sum ..
    _ ≤ ∑ i ∈ s, (((b:ℤ)-v i)*(priceEnvelope (d*a) p : ℤ) +
        ((v i:ℤ)-a)*(priceEnvelope (d*b) p : ℤ)) :=
      sum_le_sum fun i hi => price_chord d p a (v i) b hp (hv i hi).1 (hv i hi).2
    _ = _ := by
      rw [sum_add_distrib, ←sum_mul, ←sum_mul, sum_sub_distrib, sum_sub_distrib]
      simp [nsmul_eq_mul]

end IndependentCoins489584.Bins

#print axioms IndependentCoins489584.Bins.price_chord
#print axioms IndependentCoins489584.Bins.price_chord_sum

/-! ## HammingGeometricMoment -/

open Finset
open scoped BigOperators

namespace IndependentCoins489584.Bins

/-- The ell-bit ball is empty when the high part already exceeds the budget. -/
def residualBlock (w m r : ℕ) : ℕ := if r ≤ m then volume w (m-r) else 0

theorem residualBlock_le (w m r d : ℕ) (hd : 0 < d)
    (bound : d*m ≤ w-m+1) (hm : m ≤ w) :
    (residualBlock w m r : ℚ) ≤ (volume w m : ℚ)*((d : ℚ)⁻¹)^r := by
  by_cases hr : r ≤ m
  · have hv := volume_ratio_iterate w m d r bound hr hm
    have hq : (d : ℚ)^r * (volume w (m-r) : ℚ) ≤ (volume w m : ℚ) := by exact_mod_cast hv
    have hdq : (0 : ℚ) < d := by exact_mod_cast hd
    rw [residualBlock, if_pos hr, inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hdq r)).2
    simpa only [mul_comm] using hq
  · rw [residualBlock, if_neg hr]
    positivity

theorem powerset_weight {α : Type*} (u : Finset α) (t : ℚ) :
    (∑ x ∈ u.powerset, t^x.card) = (1+t)^u.card := by
  rw [Finset.sum_powerset_apply_card (fun i => t^i), add_comm 1 t, add_pow]
  simp [mul_comm]

/-- The finite geometric prefix at a nonnegative ratio below 1 is bounded
    without a limit, by multiplication with its positive denominator. -/
lemma finite_geom_le (t : ℚ) (n : ℕ) (ht : 0 ≤ t) (h1 : t < 1) :
    (∑ i ∈ range n, t^i) ≤ 1/(1-t) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-t)).2
  have geom := geom_sum_mul t n
  have pow_nonneg := pow_nonneg ht n
  linarith

/-- Sum of squared block capacities over all finite high binary words and
    an arbitrary finite range of numbers of top coins. -/
theorem high_block_square_sum (w m d c B : ℕ) (hd : 1 < d)
    (bound : d*m ≤ w-m+1) (hm : m ≤ w) :
    (∑ b ∈ range B, ∑ x ∈ (range c).powerset,
      (residualBlock w m (b+x.card) : ℚ)^2) ≤
    (volume w m : ℚ)^2 * (1+((d : ℚ)⁻¹)^2)^c / (1-((d : ℚ)⁻¹)^2) := by
  let t := ((d : ℚ)⁻¹)^2
  have hdq : (1 : ℚ) < d := by exact_mod_cast hd
  have ht : 0 ≤ t := sq_nonneg _
  have hsmall : (d:ℚ)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).2 hdq
  have hinv : (0:ℚ) < (d:ℚ)⁻¹ := by positivity
  have h1 : t < 1 := by dsimp [t]; nlinarith
  have term (r : ℕ) : (residualBlock w m r : ℚ)^2 ≤ (volume w m : ℚ)^2*t^r := by
    have hr := residualBlock_le w m r d (by omega) bound hm
    have hs := pow_le_pow_left₀ (show (0:ℚ) ≤ residualBlock w m r by positivity) hr 2
    rwa [mul_pow, ←pow_mul, mul_comm r 2, pow_mul] at hs
  have fiber (b : ℕ) :
      (∑ x ∈ (range c).powerset, (volume w m : ℚ)^2*t^(b+x.card)) =
      (volume w m : ℚ)^2*t^b*(1+t)^c := by
    calc
      _ = ((volume w m : ℚ)^2*t^b)*(∑ x ∈ (range c).powerset, t^x.card) := by
        simp only [Finset.mul_sum, pow_add, mul_assoc]
      _ = _ := by rw [powerset_weight, Finset.card_range]
  calc
    _ ≤ ∑ b ∈ range B, ∑ x ∈ (range c).powerset, (volume w m : ℚ)^2*t^(b+x.card) :=
      sum_le_sum fun b _ => sum_le_sum fun x _ => term _
    _ = (volume w m : ℚ)^2*(1+t)^c*(∑ b ∈ range B, t^b) := by
      simp_rw [fiber, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (volume w m : ℚ)^2*(1+t)^c*(1/(1-t)) :=
      mul_le_mul_of_nonneg_left (finite_geom_le t B ht h1) (by positivity)
    _ = _ := by simp [t, div_eq_mul_inv]

end IndependentCoins489584.Bins

#print axioms IndependentCoins489584.Bins.residualBlock_le
#print axioms IndependentCoins489584.Bins.high_block_square_sum

/-! ## CoinBinPairBudget -/

open Finset
open scoped BigOperators
open OMA.S_mo_489584

namespace IndependentCoins489584.Bins

private noncomputable def pairEnds (P : Finset ℕ) : ℕ × ℕ := by
  classical
  exact if h : ∃ v : ℕ × ℕ, v.1 < v.2 ∧ P = {v.1,v.2} then h.choose else (0,0)

private lemma ends_spec (P : Finset ℕ) (hp : P.card = 2) :
    (pairEnds P).1 < (pairEnds P).2 ∧ P = {(pairEnds P).1,(pairEnds P).2} := by
  obtain ⟨x,y,ne,e⟩ := Finset.card_eq_two.mp hp
  have h : ∃ v : ℕ × ℕ, v.1 < v.2 ∧ P = {v.1,v.2} := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨(x,y),h,e⟩
    · exact ⟨(y,x),h,e.trans (Finset.pair_comm x y)⟩
  simpa [pairEnds,h] using h.choose_spec

/-- In disjoint center bins, each unordered intrabin pair maps to a permitted
    positive difference and its lower center. With at most two centers per
    positive difference, the total pair budget is twice the exceptional count. -/
theorem bin_pair_budget {ι : Type*} (I : Finset ι) (C : ι → Finset ℕ)
    (S : Set ℕ) (allowed : Finset ℕ)
    (sub : ∀ i ∈ I, ∀ x ∈ C i, x ∈ S)
    (sep : Set.PairwiseDisjoint (I : Set ι) C)
    (perm : ∀ i ∈ I, ∀ x ∈ C i, ∀ y ∈ C i, x<y → y-x ∈ allowed)
    (d2 : ∀ d : ℕ, 0<d → ∀ F : Finset ℕ, (∀ x ∈ F, x∈S ∧ x+d∈S) → F.card ≤ 2) :
    (∑ i ∈ I, (C i).card.choose 2) ≤ 2*allowed.card := by
  classical
  let pairs := I.biUnion fun i => (C i).powersetCard 2
  let Δ (P : Finset ℕ) := (pairEnds P).2-(pairEnds P).1
  have separated : Set.PairwiseDisjoint (I : Set ι) (fun i => (C i).powersetCard 2) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro P hPi hPj
    obtain ⟨Pi,card⟩ := Finset.mem_powersetCard.mp hPi
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<P.card by omega)
    exact (Finset.disjoint_left.mp (sep hi hj hij)) (Pi hx) ((Finset.mem_powersetCard.mp hPj).1 hx)
  have total : pairs.card = ∑ i ∈ I, (C i).card.choose 2 := by
    dsimp [pairs]
    rw [Finset.card_biUnion separated]
    exact Finset.sum_congr rfl fun i _ => Finset.card_powersetCard 2 (C i)
  have spec (P : Finset ℕ) (hP : P∈pairs) :
      (pairEnds P).1 < (pairEnds P).2 ∧ P = {(pairEnds P).1,(pairEnds P).2} ∧
      (pairEnds P).1 ∈ S ∧ (pairEnds P).2 ∈ S ∧ Δ P ∈ allowed := by
    obtain ⟨i,hi,hpi⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hsub,card⟩ := Finset.mem_powersetCard.mp hpi
    obtain ⟨lt,eq⟩ := ends_spec P card
    have hx : (pairEnds P).1 ∈ C i := hsub (eq.ge (Finset.mem_insert_self _ _))
    have hy : (pairEnds P).2 ∈ C i := hsub (eq.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact ⟨lt,eq,sub i hi _ hx,sub i hi _ hy,perm i hi _ hx _ hy lt⟩
  have maps : ∀ P ∈ pairs, Δ P ∈ allowed := fun P hp => (spec P hp).2.2.2.2
  have fiber (d : ℕ) (_hd : d∈allowed) : (pairs.filter fun P => Δ P=d).card ≤ 2 := by
    let U := pairs.filter fun P => Δ P=d
    let lower (P : Finset ℕ) := (pairEnds P).1
    have fact {P : Finset ℕ} (hp : P∈U) :
        lower P ∈ S ∧ lower P + d ∈ S ∧ P = {lower P,lower P+d} ∧ 0<d := by
      obtain ⟨hP,eqD⟩ := Finset.mem_filter.mp hp
      obtain ⟨lt,e,hx,hy,_⟩ := spec P hP
      change (pairEnds P).2 - (pairEnds P).1 = d at eqD
      have y : (pairEnds P).2=(pairEnds P).1+d := by omega
      exact ⟨hx,y ▸ hy,by simpa only [lower,y] using e,by omega⟩
    by_cases empty : U=∅
    · change U.card ≤ 2
      simp [empty]
    · obtain ⟨P,hP⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      have inj : Set.InjOn lower (U : Set (Finset ℕ)) := by
        intro A ha B hb eq
        calc
          A = {lower A,lower A+d} := (fact ha).2.2.1
          _ = {lower B,lower B+d} := by rw [eq]
          _ = B := (fact hb).2.2.1.symm
      change U.card ≤ 2
      rw [← Finset.card_image_of_injOn inj]
      apply d2 d (fact hP).2.2.2
      intro x hx
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(fact ha).1,(fact ha).2.1⟩
  rw [←total]
  exact Finset.card_le_mul_card_image_of_maps_to maps 2 fiber

/-- Specialization to the positive-denomination unique-optimum hypothesis of
    the catalog problem, via the previously checked difference multiplicity. -/
theorem coin_bin_pair_budget {ι : Type*} (I : Finset ι) (C : ι → Finset ℕ)
    (S : Set ℕ) (allowed : Finset ℕ) (hp : ∀ x∈S, 0<x)
    (gap : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c) (hu : UniqueSSR S)
    (sub : ∀ i ∈ I, ∀ x ∈ C i, x ∈ S) (sep : Set.PairwiseDisjoint (I : Set ι) C)
    (perm : ∀ i ∈ I, ∀ x ∈ C i, ∀ y ∈ C i, x<y → y-x ∈ allowed) :
    (∑ i ∈ I, (C i).card.choose 2) ≤ 2*allowed.card :=
  bin_pair_budget I C S allowed sub sep perm
    fun _ hd F hF => IndependentCoins489584.RankTwo.difference_card_le_two hp gap hu hd F hF

/-- A finite tested set covered by center neighborhoods consumes at most
    the sum of occupancy times capacity over the partition. -/
theorem covered_sites_le {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset ι) (C : ι → Finset α) (sites : ι → α → Finset β)
    (W : Finset β) (b : ι → ℕ)
    (covers : W ⊆ I.biUnion (fun i => (C i).biUnion (sites i)))
    (cap : ∀ i ∈ I, ∀ x ∈ C i, (sites i x).card ≤ b i) :
    W.card ≤ ∑ i ∈ I, (C i).card * b i := by
  calc
    _ ≤ (I.biUnion (fun i => (C i).biUnion (sites i))).card := Finset.card_le_card covers
    _ ≤ ∑ i ∈ I, ((C i).biUnion (sites i)).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, (C i).card * b i := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ x ∈ C i, (sites i x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ C i, b i := Finset.sum_le_sum (fun x hx => cap i hi x hx)
        _ = _ := by simp

/-- The physical coin-difference theorem and per-center capacity bounds
    give a strict finite no-cover certificate via the squared bin gate. -/
theorem coin_squared_no_cover {ι β : Type*} [DecidableEq β] (I : Finset ι)
    (C : ι → Finset ℕ) (S : Set ℕ) (E : Finset ℕ) (W : Finset β)
    (sites : ι → ℕ → Finset β) (b : ι → ℕ) (S₁ S₂ : ℕ)
    (positive : ∀ x∈S, 0<x) (gaps : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c)
    (uni : UniqueSSR S) (sub : ∀ i ∈ I, ∀ x ∈ C i, x ∈ S)
    (sep : Set.PairwiseDisjoint (I : Set ι) C)
    (perm : ∀ i ∈ I, ∀ x ∈ C i, ∀ y ∈ C i, x<y → y-x ∈ E)
    (capacity : ∀ i ∈ I, ∀ x ∈ C i, (sites i x).card ≤ b i)
    (h₁ : (∑ i ∈ I, b i) ≤ S₁) (h₂ : (∑ i ∈ I, (b i)^2) ≤ S₂)
    (gate : 4*E.card*S₂ < (W.card-S₁)^2) :
    ¬ W ⊆ I.biUnion (fun i => (C i).biUnion (sites i)) := by
  intro covered
  have pairs := coin_bin_pair_budget I C S E positive gaps uni sub sep perm
  have limit := squared_no_cover I b (fun i => (C i).card) (2*E.card) W.card S₁ S₂
    pairs h₁ h₂ (by convert gate using 1 <;> ring)
  exact limit.not_ge (covered_sites_le I C sites W b covered capacity)

end IndependentCoins489584.Bins

#print axioms IndependentCoins489584.Bins.bin_pair_budget
#print axioms IndependentCoins489584.Bins.coin_bin_pair_budget
#print axioms IndependentCoins489584.Bins.covered_sites_le
#print axioms IndependentCoins489584.Bins.coin_squared_no_cover

/-! ## CenteredBinOccupancy -/

open Finset
open scoped BigOperators

namespace IndependentCoins489584.Bins

lemma centered_atom_sq (k : ℕ) : (2*k-1)^2 ≤ 8*k.choose 2 + 1 := by
  cases k with
  | zero => simp
  | succ n =>
    have hc := Nat.choose_succ_right_eq (n+1) 1
    rw [Nat.choose_one_right] at hc
    simp only [Nat.succ_sub_one] at hc
    rw [show 2*(n+1)-1=2*n+1 by omega]
    nlinarith

/-- Completing the square in the occupancy constraint gives the centered
    Cauchy bound used when the number of physical bins is small. -/
theorem centered_occupancy_sq {ι : Type*} (s : Finset ι) (b k : ι → ℕ) (K T : ℕ)
    (hK : (∑ i ∈ s, (k i).choose 2) ≤ K) (hT : s.card ≤ T) :
    (2*(∑ i ∈ s, k i*b i) - ∑ i ∈ s, b i)^2 ≤
      (8*K+T)*(∑ i ∈ s, (b i)^2) := by
  let z (i : ι) := 2*k i-1
  have upper : 2*(∑ i ∈ s, k i*b i) ≤ (∑ i ∈ s, b i) + ∑ i ∈ s, z i*b i := by
    rw [mul_sum, ←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hz : 2*k i ≤ 1+z i := by dsimp [z]; omega
    simpa only [←mul_assoc, add_mul, one_mul] using Nat.mul_le_mul_right (b i) hz
  have zsq : ∑ i ∈ s, (z i)^2 ≤ 8*K+T := by
    calc
      _ ≤ ∑ i ∈ s, (8*(k i).choose 2+1) := sum_le_sum fun i _ => centered_atom_sq (k i)
      _ = 8*(∑ i ∈ s, (k i).choose 2)+s.card := by rw [sum_add_distrib, mul_sum]; simp
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 8 hK) hT
  calc
    _ ≤ (∑ i ∈ s, z i*b i)^2 := by gcongr; omega
    _ ≤ (∑ i ∈ s, (z i)^2)*(∑ i ∈ s, (b i)^2) := sum_mul_sq_le_sq_mul_sq s z b
    _ ≤ _ := Nat.mul_le_mul_right _ zsq

theorem centered_no_cover {ι : Type*} (s : Finset ι) (b k : ι → ℕ)
    (K T W S₁ S₂ : ℕ) (hK : (∑ i ∈ s, (k i).choose 2) ≤ K) (hT : s.card ≤ T)
    (h₁ : (∑ i ∈ s, b i) ≤ S₁) (h₂ : (∑ i ∈ s, (b i)^2) ≤ S₂)
    (gate : (8*K+T)*S₂ < (2*W-S₁)^2) : (∑ i ∈ s, k i*b i) < W := by
  by_contra! large
  have h : 2*W-S₁ ≤ 2*(∑ i ∈ s, k i*b i)-∑ i ∈ s, b i := by omega
  have hsq := (Nat.pow_le_pow_left h 2).trans (centered_occupancy_sq s b k K T hK hT)
  have upper := hsq.trans (Nat.mul_le_mul_left (8*K+T) h₂)
  omega

end IndependentCoins489584.Bins

#print axioms IndependentCoins489584.Bins.centered_occupancy_sq
#print axioms IndependentCoins489584.Bins.centered_no_cover

/-! ## DyadicResidualCost -/

open Finset
open scoped BigOperators

namespace IndependentCoins489584.Bins

/-- Minimum-size cost functional for coins 1,2,...,2^s. The recursion
    keeps the low parity and halves every larger denomination. -/
def residualCost : ℕ → ℕ → ℕ
  | 0,x => x
  | s+1,x => residualCost s (x/2)+x%2

@[simp] lemma residualCost_even (s x : ℕ) :
    residualCost (s+1) (2*x) = residualCost s x := by simp [residualCost]

@[simp] lemma residualCost_odd (s x : ℕ) :
    residualCost (s+1) (2*x+1) = residualCost s x+1 := by
  simp only [residualCost]
  rw [show (2*x+1)/2=x by omega, show (2*x+1)%2=1 by omega]

@[simp] lemma residualCost_zero (s : ℕ) : residualCost s 0=0 := by
  induction s <;> simp [residualCost, *]

/-- Each individual allowable dyadic coin raises residual cost by at most one. -/
theorem residualCost_add_pow (s e x : ℕ) (he : e ≤ s) :
    residualCost s (x+2^e) ≤ residualCost s x+1 := by
  induction s generalizing e x with
  | zero =>
    have h : e=0 := by omega
    simp [h,residualCost]
  | succ s ih =>
    obtain ⟨u,hu⟩ : ∃ u, x=2*u ∨ x=2*u+1 := ⟨x/2, by omega⟩
    cases e with
    | zero =>
      obtain h|h := hu
      · simp [h]
      · rw [h, pow_zero, show 2*u+1+1=2*(u+1) by omega, residualCost_even, residualCost_odd]
        have bound := ih 0 u (by omega)
        simp only [pow_zero] at bound
        omega
    | succ e =>
      have bound := ih e u (by omega)
      obtain rfl|rfl := hu
      · rw [show 2*u+2^(e+1)=2*(u+2^e) by ring, residualCost_even, residualCost_even]
        exact bound
      · rw [show 2*u+1+2^(e+1)=2*(u+2^e)+1 by ring, residualCost_odd, residualCost_odd]
        omega

/-- Every residual representable by m old coins has binary cost at most m. -/
theorem residualCost_of_multiset (s : ℕ) (E : Multiset ℕ)
    (he : ∀ e ∈ E, e ≤ s) :
    residualCost s (E.map (fun e => 2^e)).sum ≤ E.card := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons e E ih =>
    have a := residualCost_add_pow s e (E.map (fun i => 2^i)).sum (he e (by simp))
    have b := ih (fun i hi => he _ (by simp [hi]))
    simpa only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,add_comm (2^e)] using
      a.trans (Nat.add_le_add_right b 1)

lemma residualCost_eq (s x : ℕ) :
    residualCost s x = x/(2^s) + lowWeight s x := by
  induction s generalizing x with
  | zero => simp [residualCost,lowWeight]
  | succ s ih =>
    simp only [residualCost,lowWeight,ih,Nat.div_div_eq_div_mul, pow_succ']
    omega

lemma lowWeight_even (s x : ℕ) : lowWeight (s+1) (2*x) = lowWeight s x := by simp [lowWeight]

lemma lowWeight_odd (s x : ℕ) : lowWeight (s+1) (2*x+1) = lowWeight s x+1 := by
  simp only [lowWeight]
  rw [show (2*x+1)/2=x by omega,show (2*x+1)%2=1 by omega]

/-- Splitting off a low binary word adds its Hamming weight to the high
    residual cost, including the unrestricted top-coin quotient. -/
theorem residualCost_block (c w q r : ℕ) (hr : r < 2^w) :
    residualCost (c+w) (2^w*q+r) = residualCost c q + lowWeight w r := by
  induction w generalizing r with
  | zero =>
    have z : r=0 := by simpa using hr
    simp [z,lowWeight]
  | succ w ih =>
    obtain ⟨v,hv⟩ : ∃ v, r=2*v ∨ r=2*v+1 := ⟨r/2,by omega⟩
    rcases hv with rfl|rfl
    · have hv : v < 2^w := by rw [pow_succ] at hr; omega
      rw [show 2^(w+1)*q + 2*v = 2*(2^w*q+v) by ring,
        Nat.add_succ, residualCost_even, lowWeight_even, ih v hv]
    · have hv : v < 2^w := by rw [pow_succ] at hr; omega
      rw [show 2^(w+1)*q + (2*v+1) = 2*(2^w*q+v)+1 by ring,
        Nat.add_succ, residualCost_odd, lowWeight_odd, ih v hv]
      omega

lemma lowMass_zero_threshold (l a w : ℕ) : lowMass l 0 a w = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [lowMass_succ,ih,lowHit]

lemma volume_no_coordinates (k : ℕ) : volume 0 k = 1 := by
  induction k with
  | zero => exact volume_zero 0
  | succ k ih => simp [volume_succ,ih]

/-- An entire low block has exactly the binomial-ball volume, so the prefix
    and cyclic interval count agrees with the finite subset formulation. -/
theorem lowMass_full_period (w k : ℕ) :
    lowMass w (k+1) 0 (2^w) = volume w k := by
  induction w generalizing k with
  | zero => simp [lowMass,lowHit,lowWeight,volume_no_coordinates]
  | succ w ih =>
    rw [pow_succ', show (0:ℕ)=2*0 by rfl, mass_even_even]
    cases k with
    | zero => simp [ih,lowMass_zero_threshold,volume_zero]
    | succ k =>
      change lowMass w ((k+1)+1) 0 (2^w) + lowMass w (((k+1)+1)-1) 0 (2^w) = volume (w+1) (k+1)
      rw [show ((k+1)+1)-1=k+1 by omega, ih (k+1), ih k, volume_succ_succ]
      omega

end IndependentCoins489584.Bins

#print axioms IndependentCoins489584.Bins.residualCost_of_multiset
#print axioms IndependentCoins489584.Bins.residualCost_block
#print axioms IndependentCoins489584.Bins.lowMass_full_period

/-! ## HammingEndpointMass -/

open Finset
open scoped BigOperators

namespace IndependentCoins489584.Bins

theorem maskBall_avoiding {α : Type*} [DecidableEq α] (u : Finset α) (k : ℕ) (a : α) :
    (maskBall u k).filter (fun t => a ∉ t) = maskBall (u.erase a) k := by
  ext t
  simp only [mem_filter, mem_maskBall]
  constructor
  · rintro ⟨⟨tu,tk⟩,absent⟩
    refine ⟨?_,tk⟩
    intro x hx
    exact mem_erase.mpr ⟨fun h => absent (h ▸ hx),tu hx⟩
  · rintro ⟨te,tk⟩
    exact ⟨⟨te.trans (erase_subset _ _),tk⟩,fun ha => (mem_erase.mp (te ha)).1 rfl⟩

/-- Weighted zero-coordinate moment. Restricted to dyadic place values
    on the high coordinates, this is the prefix-mass identity used in
    the exact wide-bin price formula. -/
theorem missing_coordinate_moment {α : Type*} [DecidableEq α]
    (u H : Finset α) (k : ℕ) (weight : α → ℕ) (sub : H ⊆ u) :
    (∑ t ∈ maskBall u k, ∑ j ∈ H, if j∈t then 0 else weight j) =
      volume (u.card-1) k*(∑ j ∈ H, weight j) := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j hj
  calc
    _ = ∑ _t ∈ (maskBall u k).filter (fun t => j ∉ t), weight j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro t _
      by_cases h : j∈t <;> simp [h]
    _ = _ := by simp [maskBall_avoiding, card_maskBall, card_erase_of_mem (sub hj)]

def crossedWindow {α : Type*} [DecidableEq α] (old new cut : Finset α) : Finset α :=
  (old \ cut) ∪ (new ∩ cut)

/-- The mixed-window occupation is the old count plus the incoming prefix
    count minus its old prefix count, with no subtraction in the statement. -/
theorem crossedWindow_balance {α : Type*} [DecidableEq α] (old new cut : Finset α) :
    (crossedWindow old new cut).card + (old ∩ cut).card = old.card + (new ∩ cut).card := by
  have dis : Disjoint (old \ cut) (new ∩ cut) :=
    disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2)
  rw [crossedWindow,card_union_of_disjoint dis]
  have h := card_sdiff_add_card_inter old cut
  omega

theorem crossedWindow_monotone {α : Type*} [DecidableEq α] (old new a b : Finset α)
    (hn : old ⊆ new) (hab : a ⊆ b) : crossedWindow old new a ⊆ crossedWindow old new b := by
  intro x hx
  rw [crossedWindow,mem_union] at hx ⊢
  rcases hx with h|h
  · by_cases hb : x∈b
    · exact Or.inr (mem_inter.mpr ⟨hn (mem_sdiff.mp h).1,hb⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,hb⟩)
  · exact Or.inr (mem_inter.mpr ⟨(mem_inter.mp h).1,hab (mem_inter.mp h).2⟩)

theorem crossedWindow_antitone {α : Type*} [DecidableEq α] (old new a b : Finset α)
    (hn : new ⊆ old) (hab : a ⊆ b) : crossedWindow old new b ⊆ crossedWindow old new a := by
  intro x hx
  rw [crossedWindow,mem_union] at hx ⊢
  rcases hx with h|h
  · exact Or.inl (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun ha => (mem_sdiff.mp h).2 (hab ha)⟩)
  · by_cases ha : x∈a
    · exact Or.inr (mem_inter.mpr ⟨(mem_inter.mp h).1,ha⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨hn (mem_inter.mp h).1,ha⟩)

/-- Summing monotone endpoint maxima adds just the net positive endpoint
    change. This formula also treats a descending sequence exactly. -/
theorem sum_endpoint_max (f : ℕ → ℕ) (R : ℕ)
    (h : MonotoneOn f (Set.Icc 0 R) ∨ AntitoneOn f (Set.Icc 0 R)) :
    (∑ j ∈ range R, max (f j) (f (j+1))) =
      (∑ j ∈ range R, f j) + (f R-f 0) := by
  have hi (j : ℕ) (hj : j∈ range R) : j∈Set.Icc 0 R ∧ j+1∈Set.Icc 0 R := by
    have m := mem_range.mp hj
    simp only [Set.mem_Icc]
    omega
  have h0 : 0 ∈ Set.Icc 0 R := by simp
  have hR : R ∈ Set.Icc 0 R := by simp
  rcases h with up|down
  · have eq : (∑ j ∈ range R, max (f j) (f (j+1))) = ∑ j ∈ range R, f (j+1) :=
      sum_congr rfl fun j hj => max_eq_right (up (hi j hj).1 (hi j hj).2 (by omega))
    rw [eq]
    have e₁ := sum_range_succ f R
    have e₂ := sum_range_succ' f R
    have le := up h0 hR (Nat.zero_le R)
    omega
  · have eq : (∑ j ∈ range R, max (f j) (f (j+1))) = ∑ j ∈ range R, f j :=
      sum_congr rfl fun j hj => max_eq_left (down (hi j hj).1 (hi j hj).2 (by omega))
    rw [eq]
    have le := down h0 hR (Nat.zero_le R)
    omega

/-- Exact sum of the maximum endpoints. All terms are natural numbers and
    the two prefix sums may be replaced by their weighted-coordinate moments. -/
theorem crossed_endpoint_sum {α : Type*} [DecidableEq α] (old new : Finset α)
    (cut : ℕ → Finset α) (R : ℕ) (nested : old ⊆ new ∨ new ⊆ old)
    (inc : MonotoneOn cut (Set.Icc 0 R)) (h0 : cut 0 = ∅)
    (endOld : old ⊆ cut R) (endNew : new ⊆ cut R) :
    (∑ j ∈ range R, max (crossedWindow old new (cut j)).card
      (crossedWindow old new (cut (j+1))).card) +
      (∑ j ∈ range R, (old ∩ cut j).card) =
    R*old.card + (∑ j ∈ range R, (new ∩ cut j).card) + (new.card-old.card) := by
  let f (j : ℕ) := (crossedWindow old new (cut j)).card
  have f0 : f 0 = old.card := by simp [f,crossedWindow,h0]
  have fR : f R = new.card := by
    simp [f,crossedWindow,Finset.sdiff_eq_empty_iff_subset.mpr endOld,
      Finset.inter_eq_left.mpr endNew]
  have order : MonotoneOn f (Set.Icc 0 R) ∨ AntitoneOn f (Set.Icc 0 R) := by
    rcases nested with h|h
    · exact Or.inl (fun _ hx _ hy le => card_le_card (crossedWindow_monotone old new _ _ h (inc hx hy le)))
    · exact Or.inr (fun _ hx _ hy le => card_le_card (crossedWindow_antitone old new _ _ h (inc hx hy le)))
  have balance : (∑ j ∈ range R, f j)+(∑ j ∈ range R, (old ∩ cut j).card) =
      R*old.card+(∑ j ∈ range R, (new ∩ cut j).card) := by
    calc
      _ = ∑ j ∈ range R, (f j+(old ∩ cut j).card) := (sum_add_distrib ..).symm
      _ = ∑ j ∈ range R, (old.card+(new ∩ cut j).card) :=
        sum_congr rfl fun j _ => crossedWindow_balance old new (cut j)
      _ = _ := by simp [sum_add_distrib,nsmul_eq_mul]
  have proper := sum_endpoint_max f R order
  rw [fR,f0] at proper
  change (∑ j ∈ range R, max (f j) (f (j+1))) + _ = _
  omega

end IndependentCoins489584.Bins
#print axioms IndependentCoins489584.Bins.missing_coordinate_moment
#print axioms IndependentCoins489584.Bins.crossedWindow_balance
#print axioms IndependentCoins489584.Bins.sum_endpoint_max

#print axioms IndependentCoins489584.Bins.crossed_endpoint_sum

/-! ## FiniteGateArithmetic -/

open Finset
open scoped BigOperators

namespace IndependentCoins489584.Bins

/-- Successive binomial coefficient, Hamming ball, and total residual count. -/
structure VolumeRow where
  coeff : ℕ
  ball : ℕ
  mass : ℕ
  deriving DecidableEq, Repr

/-- Linear work in the radius even when the binary dimension is very large. -/
def fastVolumeRow (n : ℕ) : ℕ → VolumeRow
  | 0 => ⟨1,1,1⟩
  | k+1 =>
    let prev := fastVolumeRow n k
    let next := prev.coeff*(n-k)/(k+1)
    let ball := prev.ball+next
    ⟨next,ball,prev.mass+ball⟩

def residualMass (n k : ℕ) : ℕ := ∑ j ∈ range (k+1), volume n j

theorem fastVolumeRow_spec (n k : ℕ) :
    fastVolumeRow n k = ⟨n.choose k,volume n k,residualMass n k⟩ := by
  induction k with
  | zero => simp [fastVolumeRow,volume_zero,residualMass]
  | succ k ih =>
    have next : n.choose k*(n-k)/(k+1) = n.choose (k+1) := by
      rw [← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
    have mass : residualMass n (k+1) = residualMass n k + volume n (k+1) := by
      simp only [residualMass,Finset.sum_range_succ]
    simp only [fastVolumeRow,ih,next,volume_succ,mass]

/-- Boolean interfaces use exact arithmetic and avoid square roots. Their
    semantic hypotheses are separately supplied by the moment certificates. -/
def passesSquared (W K S₁ S₂ : ℕ) : Bool := decide (2*K*S₂ < (W-S₁)^2)

theorem passesSquared_sound {ι : Type*} (s : Finset ι) (b k : ι → ℕ)
    (K W S₁ S₂ : ℕ) (hk : (∑ i ∈ s, (k i).choose 2) ≤ K)
    (hb₁ : (∑ i ∈ s, b i) ≤ S₁) (hb₂ : (∑ i ∈ s, (b i)^2) ≤ S₂)
    (pass : passesSquared W K S₁ S₂ = true) : (∑ i ∈ s, k i*b i) < W := by
  have gate : 2*K*S₂ < (W-S₁)^2 := of_decide_eq_true pass
  by_contra! not_lt
  have h : W-S₁ ≤ (∑ i ∈ s, k i*b i)-∑ i ∈ s, b i := by omega
  have z := (Nat.pow_le_pow_left h 2).trans (occupancy_excess_sq s b k K hk)
  have stop := z.trans (Nat.mul_le_mul_left (2*K) hb₂)
  omega

end IndependentCoins489584.Bins

#print axioms IndependentCoins489584.Bins.fastVolumeRow_spec
#print axioms IndependentCoins489584.Bins.passesSquared_sound
