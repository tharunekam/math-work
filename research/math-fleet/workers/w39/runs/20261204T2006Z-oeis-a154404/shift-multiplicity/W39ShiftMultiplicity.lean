import WitnessLower

namespace W39ShiftMultiplicity

open HouZengCertificate
open scoped BigOperators

def Represents (u : ℕ) (z : ℕ × ℕ) : Prop :=
  2 ≤ z.1 ∧ 1 ≤ z.2 ∧ Nat.fib z.1 + catalan z.2 = u

def pairs (u : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 (u+1)) ×ˢ (Finset.Icc 1 u)).filter
    (fun z => Nat.fastFib z.1 + catalanValue z.2 = u)

def smallPairs (u : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 9) ×ˢ (Finset.Icc 1 4)).filter
    (fun z => Nat.fastFib z.1 + catalanValue z.2 = u)

theorem catalan_index (t : ℕ) : t ≤ catalan t := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simp
    · have step := twice_catalan_le_next k (by omega)
      omega

theorem mem_pairs {u : ℕ} {z : ℕ × ℕ} : z ∈ pairs u ↔ Represents u z := by
  rcases z with ⟨s,t⟩
  simp only [pairs, Represents, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Nat.fastFib_eq, catalanValue_eq]
  constructor
  · rintro ⟨⟨⟨hs,_⟩,⟨ht,_⟩⟩,he⟩
    exact ⟨hs,ht,he⟩
  · rintro ⟨hs,ht,he⟩
    have hF := Nat.le_fib_add_one s
    have hC := catalan_index t
    exact ⟨⟨⟨hs, by omega⟩, ⟨ht, by omega⟩⟩, he⟩

theorem catalan_recurrence (t : ℕ) :
    (t+2)*catalan (t+1) = 2*(2*t+1)*catalan t := by
  have h := Nat.succ_mul_centralBinom_succ t
  rw [← succ_mul_catalan_eq_centralBinom (t+1), ← succ_mul_catalan_eq_centralBinom t] at h
  have e : (t+1)*((t+2)*catalan (t+1)) = (t+1)*(2*(2*t+1)*catalan t) := by
    nlinarith only [h]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < t+1) e

theorem catalan_triples {t : ℕ} (ht : 5 ≤ t) : 3*catalan t < catalan (t+1) := by
  have hpos : 0 < catalan t := lt_of_lt_of_le (by omega : 0 < t) (catalan_index t)
  have coef : 3*(t+2) < 2*(2*t+1) := by omega
  have z := Nat.mul_lt_mul_of_pos_right coef hpos
  by_contra! h
  have b := Nat.mul_le_mul_left (t+2) h
  nlinarith only [b, catalan_recurrence t, z]

theorem band_index {f : ℕ → ℕ} (hm : Monotone f) {i j u : ℕ}
    (a : f i ≤ u) (b : u < f (i+1)) (c : f j ≤ u) (d : u < f (j+1)) : i=j := by
  rcases lt_trichotomy i j with hi | he | hj
  · have h := hm (show i+1 ≤ j by omega)
    omega
  · exact he
  · have h := hm (show j+1 ≤ i by omega)
    omega

theorem catalan_injective {t v : ℕ} (ht : 1 ≤ t) (hv : 1 ≤ v)
    (h : catalan t = catalan v) : t=v := by
  have a := twice_catalan_le_next t (by omega : 0 < t)
  have b := twice_catalan_le_next v (by omega : 0 < v)
  have ct := catalan_index t
  have cv := catalan_index v
  exact band_index catalan_monotone (u := catalan t) (by omega) (by omega) (by omega) (by omega)

theorem fib_band_unique {u : ℕ} {x y : ℕ × ℕ} (hx : Represents u x) (hy : Represents u y)
    (ax : u < Nat.fib (x.1+1)) (ay : u < Nat.fib (y.1+1)) : x=y := by
  obtain ⟨_,tx,ex⟩ := hx
  obtain ⟨_,ty,ey⟩ := hy
  have eqs : x.1=y.1 := band_index Nat.fib_mono (by omega) ax (by omega) ay
  rw [eqs] at ex
  exact Prod.ext eqs (catalan_injective tx ty (by omega))

theorem cat_band_unique {u : ℕ} {x y : ℕ × ℕ} (hx : Represents u x) (hy : Represents u y)
    (ax : u < catalan (x.2+1)) (ay : u < catalan (y.2+1)) : x=y := by
  obtain ⟨sx,_,ex⟩ := hx
  obtain ⟨sy,_,ey⟩ := hy
  have eqt : x.2=y.2 := band_index catalan_monotone (by omega) ax (by omega) ay
  rw [eqt] at ex
  have eqf : Nat.fib x.1 = Nat.fib y.1 := by omega
  exact Prod.ext (Nat.fib_strictMonoOn.injOn sx sy eqf) eqt

theorem lies_in_band {u : ℕ} {z : ℕ × ℕ} (hu : 35 < u) (hz : Represents u z) :
    u < Nat.fib (z.1+1) ∨ u < catalan (z.2+1) := by
  rcases z with ⟨s,t⟩
  change 2 ≤ s ∧ 1 ≤ t ∧ Nat.fib s + catalan t = u at hz
  change u < Nat.fib (s+1) ∨ u < catalan (t+1)
  obtain ⟨hs,_,he⟩ := hz
  have hnext := Nat.fib_add_one (n := s) (by omega)
  by_cases h : catalan t < Nat.fib (s-1)
  · exact Or.inl (by omega)
  have hprev := Nat.fib_add_one (n := s-1) (by omega)
  rw [show s-1+1=s by omega] at hprev
  have hle := Nat.fib_mono (Nat.sub_le (s-1) 1)
  by_cases big : 5 ≤ t
  · have hg := catalan_triples big
    exact Or.inr (by omega)
  · have h4 := catalan_monotone (show t ≤ 4 by omega)
    have c4 : catalan 4 = 14 := by rw [← catalanValue_eq]; decide
    have f8 : Nat.fib 8 = 21 := by decide
    have hi : s-1 < 8 := by
      by_contra! bad
      have hm := Nat.fib_mono bad
      omega
    have hm := Nat.fib_mono (show s ≤ 8 by omega)
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem small_table : ∀ i : Fin 36, (smallPairs i.val).card ≤ 2 := by decide

theorem small_card {u : ℕ} (hu : u ≤ 35) : (pairs u).card ≤ 2 := by
  have sub : pairs u ⊆ smallPairs u := by
    intro z hz
    obtain ⟨hs,ht,he⟩ := mem_pairs.mp hz
    have f10 : Nat.fib 10 = 55 := by decide
    have c5 : catalan 5 = 42 := by rw [← catalanValue_eq]; decide
    have sh : z.1 ≤ 9 := by
      by_contra! bad
      have hm := Nat.fib_mono (show 10 ≤ z.1 by omega)
      omega
    have th : z.2 ≤ 4 := by
      by_contra! bad
      have hm := catalan_monotone (show 5 ≤ z.2 by omega)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hs,sh⟩, Finset.mem_Icc.mpr ⟨ht,th⟩⟩,
      by simpa only [Nat.fastFib_eq, catalanValue_eq] using he⟩
  exact (Finset.card_le_card sub).trans (small_table ⟨u,by omega⟩)

theorem card_le_two (u : ℕ) : (pairs u).card ≤ 2 := by
  by_cases low : u ≤ 35
  · exact small_card low
  · by_contra! h
    obtain ⟨a,b,c,ma,mb,mc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
    have ha := mem_pairs.mp ma
    have hb := mem_pairs.mp mb
    have hc := mem_pairs.mp mc
    have hi : 35 < u := by omega
    rcases lies_in_band hi ha with ba | ba <;>
      rcases lies_in_band hi hb with bb | bb <;>
      rcases lies_in_band hi hc with bc | bc
    all_goals first
      | exact hab (fib_band_unique ha hb ba bb)
      | exact hac (fib_band_unique ha hc ba bc)
      | exact hbc (fib_band_unique hb hc bb bc)
      | exact hab (cat_band_unique ha hb ba bb)
      | exact hac (cat_band_unique ha hc ba bc)
      | exact hbc (cat_band_unique hb hc bb bc)

theorem pairs_three : pairs 3 = {(2,2),(3,1)} := by decide
theorem card_three : (pairs 3).card = 2 := by decide

theorem registered_residual {n p s t : ℕ} (hw : WitnessAt n (p,s,t)) :
    (s,t) ∈ pairs (n-p) := by
  obtain ⟨_,_,hs,_,ht,_,he⟩ := hw
  change p + Nat.fib s + catalan t = n at he
  apply mem_pairs.mpr
  exact ⟨hs,ht,by change Nat.fib s + catalan t = n-p; omega⟩

def registeredTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (n+1) ×ˢ (Finset.Icc 2 (n+1) ×ˢ Finset.Icc 1 n))).filter
    (fun x => x.1.Prime ∧ Odd x.1 ∧ x.1 + Nat.fib x.2.1 + catalan x.2.2 = n)

def primeSummands (n : ℕ) : Finset ℕ := (registeredTriples n).image Prod.fst

theorem registered_mem {n p s t : ℕ} (hx : (p,s,t) ∈ registeredTriples n) :
    WitnessAt n (p,s,t) := by
  obtain ⟨hb,hp,ho,he⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,hpair⟩ := Finset.mem_product.mp hb
  obtain ⟨hs,ht⟩ := Finset.mem_product.mp hpair
  obtain ⟨sl,sh⟩ := Finset.mem_Icc.mp hs
  obtain ⟨tl,th⟩ := Finset.mem_Icc.mp ht
  exact ⟨hp,ho,sl,sh,tl,th,he⟩

theorem prime_fiber (n p : ℕ) :
    ((registeredTriples n).filter (fun z => z.1=p)).card ≤ 2 := by
  refine le_trans ?_ (card_le_two (n-p))
  apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ × ℕ => z.2)
  · rintro ⟨q,s,t⟩ hz
    obtain ⟨hh, eqp⟩ := Finset.mem_filter.mp hz
    change q=p at eqp
    subst q
    exact registered_residual (registered_mem hh)
  · rintro ⟨q,s,t⟩ hx ⟨v,y,z⟩ hy he
    have hq := (Finset.mem_filter.mp hx).2
    have hv := (Finset.mem_filter.mp hy).2
    exact Prod.ext (hq.trans hv.symm) he

theorem indexed_le_twice_distinct (n : ℕ) : OMA.S_oeis_a154404.a n ≤ 2*(primeSummands n).card := by
  change (registeredTriples n).card ≤ _
  rw [Finset.card_eq_sum_card_image Prod.fst (registeredTriples n)]
  calc
    _ ≤ ∑ _p ∈ (registeredTriples n).image Prod.fst, 2 := Finset.sum_le_sum (fun p _ => prime_fiber n p)
    _ = 2*(primeSummands n).card := by simp [primeSummands, Nat.mul_comm]

end W39ShiftMultiplicity

#print axioms W39ShiftMultiplicity.catalan_index
#print axioms W39ShiftMultiplicity.mem_pairs
#print axioms W39ShiftMultiplicity.catalan_recurrence
#print axioms W39ShiftMultiplicity.catalan_triples
#print axioms W39ShiftMultiplicity.band_index
#print axioms W39ShiftMultiplicity.catalan_injective
#print axioms W39ShiftMultiplicity.fib_band_unique
#print axioms W39ShiftMultiplicity.cat_band_unique
#print axioms W39ShiftMultiplicity.lies_in_band
#print axioms W39ShiftMultiplicity.small_table
#print axioms W39ShiftMultiplicity.small_card
#print axioms W39ShiftMultiplicity.card_le_two
#print axioms W39ShiftMultiplicity.pairs_three
#print axioms W39ShiftMultiplicity.card_three
#print axioms W39ShiftMultiplicity.registered_residual
#print axioms W39ShiftMultiplicity.registered_mem
#print axioms W39ShiftMultiplicity.prime_fiber
#print axioms W39ShiftMultiplicity.indexed_le_twice_distinct
