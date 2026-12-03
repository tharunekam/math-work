import TopBox

/-! Likelihood comparison of finite hypergeometric marginals with reference weights. -/

namespace MO121687.TopBox
open MO121687.TopOrder
open scoped BigOperators

/-- Unnormalized mass for g draws without replacement, with s of n successes. -/
def hyp (n s g i : ℕ) : ℕ := s.choose i * (n-s).choose (g-i)

/-- The adjacent hypergeometric recurrence, restricted to the positive lower
support, has no truncated-subtraction boundary term. -/
theorem hyp_succ {n s g i : ℕ} (hi : i < g) (hsupp : g-i ≤ n-s) :
    hyp n s g (i+1) * ((i+1)*(n-s-(g-i)+1)) =
      hyp n s g i * ((s-i)*(g-i)) := by
  have hc : (n-s).choose (g-(i+1)) * (n-s-(g-i)+1) =
      (n-s).choose (g-i) * (g-i) := by
    have ht := (Nat.choose_succ_right_eq (n-s) (g-(i+1))).symm
    rwa [show g-(i+1)+1 = g-i by omega,
      show n-s-(g-(i+1)) = n-s-(g-i)+1 by omega] at ht
  unfold hyp
  calc
    _ = (s.choose (i+1) * (i+1)) * ((n-s).choose (g-(i+1)) * (n-s-(g-i)+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq, hc]; ring

/-- Adjacent reference cross-products imply monotonicity even when the
hypergeometric weights vanish on an initial part of the reference support. -/
theorem monotone_hyp_ratio {n s g : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i ≤ g, 0 < r i)
    (hc : ∀ i < g, g-i ≤ n-s →
      r (i+1) * ((i+1)*(n-s-(g-i)+1)) ≤ r i * ((s-i)*(g-i))) :
    MonotoneOn (fun i => (hyp n s g i : ℚ) / (r i : ℚ)) (↑(Finset.range (g+1)) : Set ℕ) := by
  have setEq : (↑(Finset.range (g+1)) : Set ℕ) = Set.Icc 0 g := by ext x; simp [Nat.lt_succ_iff]
  rw [setEq]
  apply monotoneOn_ratio_Icc
  · intro i hi
    exact_mod_cast hr i hi.2
  · intro i _ hi
    by_cases hsup : g-i ≤ n-s
    · have hmul := Nat.mul_le_mul_left (hyp n s g i) (hc i hi hsup)
      have hre := hyp_succ (n := n) (s := s) hi hsup
      have hz : 0 < (i+1)*(n-s-(g-i)+1) := Nat.mul_pos (by omega) (by omega)
      have hh : hyp n s g i * r (i+1) * ((i+1)*(n-s-(g-i)+1)) ≤
          hyp n s g (i+1) * r i * ((i+1)*(n-s-(g-i)+1)) := by
        calc
          _ ≤ r i * (hyp n s g i * ((s-i)*(g-i))) := by
            simpa only [mul_comm, mul_left_comm, mul_assoc] using hmul
          _ = _ := by rw [← hre]; ring
      exact_mod_cast (Nat.le_of_mul_le_mul_right hh hz)
    · have hzero : hyp n s g i = 0 := by simp [hyp, Nat.choose_eq_zero_of_lt (by omega : n-s < g-i)]
      simp only [hzero, Nat.cast_zero, zero_mul]
      positivity

/-- At each grid edge, check a linear inequality at the minimum dimension N
and its asymptotic slope. The success proportion lower bound is K / m. -/
def RefOK (N m K g : ℕ) (r : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.range (g+1), 0 < r i) ∧
  ∀ i ∈ Finset.range g,
    let A := r (i+1)*(i+1)
    let B := r i*(g-i)
    A*m ≤ (A+B)*K ∧ (A*N+B*i)*m ≤ (A+B)*(K*N) + A*(g-i-1)*m

instance (N m K g : ℕ) (r : ℕ → ℕ) : Decidable (RefOK N m K g r) := by
  unfold RefOK
  infer_instance

/-- One finite edge test transports to every dimension n ≥ N and every
success fraction at least K/m, by affine interpolation of cross products. -/
theorem monotone_hyp_ratio_of_refOK {n s g N m K : ℕ} {r : ℕ → ℕ} (hm : 0 < m)
    (hN : N ≤ n) (hgs : g ≤ s) (hsn : s ≤ n) (hfrac : K*n ≤ m*s)
    (h : RefOK N m K g r) :
    MonotoneOn (fun i => (hyp n s g i : ℚ) / (r i : ℚ)) (↑(Finset.range (g+1)) : Set ℕ) := by
  apply monotone_hyp_ratio (fun i hi => h.1 i (Finset.mem_range.mpr (by omega)))
  intro i hi hsup
  let A := r (i+1)*(i+1)
  let B := r i*(g-i)
  obtain ⟨hsl,hbase⟩ := h.2 i (Finset.mem_range.mpr hi)
  change A*m ≤ (A+B)*K at hsl
  change (A*N+B*i)*m ≤ (A+B)*(K*N) + A*(g-i-1)*m at hbase
  have hdiff := Nat.mul_le_mul_right (n-N) hsl
  have hbound : (A*n+B*i)*m ≤ (A+B)*(K*n) + A*(g-i-1)*m := by
    have he : n = N+(n-N) := by omega
    calc
      _ = (A*N+B*i)*m + (A*m)*(n-N) := by
        conv_lhs => rw [he]
        ring
      _ ≤ ((A+B)*(K*N)+A*(g-i-1)*m) + ((A+B)*K)*(n-N) := Nat.add_le_add hbase hdiff
      _ = _ := by
        conv_rhs => rw [he]
        ring
  have hf := Nat.mul_le_mul_left (A+B) hfrac
  have hsmall : (A*n+B*i)*m ≤ ((A+B)*s+A*(g-i-1))*m := by
    exact hbound.trans (by nlinarith only [hf])
  have hedge := Nat.le_of_mul_le_mul_right hsmall hm
  have hnEq : (n-s-(g-i)+1) + s + (g-i-1) = n := by omega
  have hsEq : (s-i)+i=s := by omega
  have hA := congrArg (A * ·) hnEq
  have hB := congrArg (B * ·) hsEq
  have hd : A*(n-s-(g-i)+1) ≤ B*(s-i) := by nlinarith only [hA,hB,hedge]
  simpa only [A, B, mul_comm, mul_left_comm, mul_assoc] using hd

/-- From three executable checks to all actual middle-density subset pairs in
all n ≥ 229. The verified grid is the integer-scaled direct gain. -/
theorem middle_hyper_upper {n s g d : ℕ} {us vs : Array ℕ}
    (hn : 229 ≤ n) (hs : s ≤ n-1) (hmid : n ≤ 2*s+1)
    (hdense : 34*(s-1) < 31*(n-1)) (hg : g ≤ 39)
    (hd : 2 ≤ d) (hdeg : d ≤ 3*g)
    (hu : RefOK 229 229 114 g (weight us))
    (hv : RefOK 229 3893 650 g (weight vs))
    (href : checkRef g us vs = true) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => (hyp n s g z.1 : ℚ) * (hyp n (2*n-2-2*s) g z.2 : ℚ) *
        (gap g d z.1 z.2 : ℚ)) := by
  refine upperMass_of_reference (U := fun i => (hyp n s g i : ℚ))
    (V := fun j => (hyp n (2*n-2-2*s) g j : ℚ)) hd hdeg href ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact_mod_cast hu.1 i hi
  · intro i hi; exact_mod_cast hv.1 i hi
  · intro i hi; positivity
  · intro j hj; positivity
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hu
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hv

/-- Exchange which subset is drawn first when two labeled subsets are disjoint. -/
theorem choose_disjoint (n a b : ℕ) :
    n.choose a * (n-a).choose b = n.choose b * (n-b).choose a := by
  have hl := Nat.choose_mul (n := n) (k := a+b) (s := a) (by omega)
  have hr := Nat.choose_mul (n := n) (k := a+b) (s := b) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hl hr
  rw [← hl, ← hr, Nat.choose_symm_add]

/-- The two unnormalized conventions for the hypergeometric support differ
by a fixed factor independent of the observed count. -/
theorem hyp_normalization {n s g i : ℕ} (hs : s ≤ n) (hg : g ≤ n)
    (hi : i ≤ s) (hj : i ≤ g) :
    n.choose s * hyp n s g i =
      n.choose g * (g.choose i * (n-g).choose (s-i)) := by
  unfold hyp
  rw [←Nat.mul_assoc, Nat.choose_mul hi, ←Nat.mul_assoc (n.choose g), Nat.choose_mul hj]
  rw [Nat.mul_assoc, Nat.mul_assoc]
  congr 1
  have h := choose_disjoint (n-i) (s-i) (g-i)
  rwa [show n-i-(s-i)=n-s by omega, show n-i-(g-i)=n-g by omega] at h

/-- Integer counts used for small dimensions with both supports truncated. -/
def hypWeights (n s g : ℕ) : Array ℕ :=
  ((List.range (g+1)).map fun i => binom s i * binom (n-s) (g-i)).toArray

theorem weight_hypWeights {n s g i : ℕ} (hi : i ≤ g) :
    weight (hypWeights n s g) i = hyp n s g i := by
  simp [weight,hypWeights,hyp,binom_eq_choose, Nat.lt_succ_of_le hi]

/-- A single actual dimension can use its integer marginals directly, including
zeros at either end of the support. No ratio comparison is needed. -/
theorem actual_hyper_upper_of_check {n s b g d : ℕ} (hd : 2 ≤ d) (hdeg : d ≤ 3*g)
    (h : checkRef g (hypWeights n s g) (hypWeights n b g) = true) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => (hyp n s g z.1 : ℚ) * (hyp n b g z.2 : ℚ) * (gap g d z.1 z.2 : ℚ)) := by
  intro t hts ht
  have h0 := upperMass_of_checkRef hd hdeg h t hts ht
  refine h0.trans_eq (Finset.sum_congr rfl ?_)
  intro z hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp (hts hz)
  rw [Finset.mem_range_succ_iff] at hx hy
  simp only [signedGap,Int.cast_mul,Int.cast_natCast,weight_hypWeights hx,weight_hypWeights hy]

end MO121687.TopBox
