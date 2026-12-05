import HighBase

namespace AdjacentMoments

theorem count_replicate_true (n : Nat) :
    markCount (List.replicate n true)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,markCount,ih]

theorem exponentSum_ge_count (bs : List Bool) (k : Nat) :
    k*markCount bs ≤ exponentSum k bs := by
  induction bs generalizing k with
  | nil => simp [markCount,exponentSum]
  | cons bit bs ih =>
    have next := ih (k+1)
    rw [Nat.add_mul,Nat.one_mul] at next
    cases bit <;> simp only [markCount,exponentSum,Nat.mul_add,Nat.mul_one] <;> omega

theorem rising_pos (d n : Nat) (hd : 0<d) : 0<rising d n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (by omega)

theorem mono_chain (q : State) (mono : ∀d,q d≤q (d+1)) (d n : Nat) :
     q d≤q (d+n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (mono _)

/-- Any high word with w marks forces a multiplicative growth factor
    2^(kw) above the pre-existing ordinary row. -/
theorem growth_by_mark_count (q : State) (mono : ∀d,q d≤q (d+1)) (k : Nat)
    (bs : List Bool) :
    2^(k*markCount bs)*q 1 ≤ applyBits q k bs 1 := by
  have ex := exponentSum_ge_count bs k
  have h1 := Nat.pow_le_pow_right (by decide : 0<2) ex
  have h2 := rising_pos 1 (markCount bs) (by decide)
  have h3 := mono_chain q mono 1 (markCount bs)
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul h1 (show 1≤rising 1 (markCount bs) by omega)) h3
  rw [Nat.mul_one] at bound
  exact Nat.le_trans bound (complete_high_monomial bs q 1 k)

/-- The affine growth comparison used after the forced high word. -/
theorem affine_growth_exponent (A B K j D : Nat) (hA : 0<A) (hD : 0<D)
    (h : 2^D*(A+B*2^K)≤A+B*2^j) : K+D<j := by
  have big : 2≤2^D := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤D by omega)
  have gt : A<2^D*A := by
    have t := Nat.mul_le_mul_right A big
    omega
  by_cases hj : K+D<j
  · exact hj
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show j≤K+D by omega)
  have ble := Nat.mul_le_mul_left B le
  rw [Nat.pow_add] at ble
  have id : 2^D*(A+B*2^K)=2^D*A+B*(2^K*2^D) := by grind
  omega


/-- For the two positive affine targets based on the same exceptional base,
    success at both high translates forces an (R+1)-fold gap, once the second
    exponent reaches K+R+1. The previously proved doubling treats earlier
    exponents when K>R. -/
theorem exceptional_minimum_spacing (base : List Bool) (R K a b : Nat)
    (hR : 0<R) (hK : K=R+1+a)
    (hA : applyBits (fun _=>1) R base 3<2^K)
    (hB : 3*applyBits (fun _=>1) R base 4<2^K)
    (small : Extends (fun _=>1) R
      (applyBits (fun _=>1) R base 3+(3*applyBits (fun _=>1) R base 4)*2^K))
    (large : Extends (fun _=>1) R
      (applyBits (fun _=>1) R base 3+(3*applyBits (fun _=>1) R base 4)*2^(K+(R+1)+b))) :
    (R+1)*K<K+(R+1)+b := by
  obtain ⟨low,hi,_,initial,hlen,mask,finished⟩ :=
    exceptional_forced_word base R K a b hR hK hA hB small large
  let q := applyBits (fun _=>1) R low
  have mono := bits_mono low (fun _=>1) R (fun d=>Nat.le_refl _)
  have count : markCount hi=R := by
    cases R with
    | zero => omega
    | succ n =>
      rw [forced_word_shape n hi (by omega) (by exact mask)]
      simp [markCount,count_replicate_true]
  have cost := growth_by_mark_count q mono K hi
  rw [count] at cost
  change q 1= _ at initial
  rw [initial] at cost
  obtain ⟨v,hv⟩ := extension_residue finished
  have basePos := bits_positive base (fun _=>1) R (fun _=>Nat.zero_lt_one) 3
  have pos : 0<K*R := Nat.mul_pos (by omega) hR
  have bound : 2^(K*R)*(applyBits (fun _=>1) R base 3+
      (3*applyBits (fun _=>1) R base 4)*2^K) ≤
      applyBits (fun _=>1) R base 3+(3*applyBits (fun _=>1) R base 4)*2^(K+(R+1)+b) := by
    dsimp [q] at cost
    omega
  have result := affine_growth_exponent _ _ _ _ _ basePos pos bound
  have id : (R+1)*K=K+K*R := by grind
  omega

#print axioms exceptional_minimum_spacing
#print axioms growth_by_mark_count
#print axioms affine_growth_exponent
end AdjacentMoments
