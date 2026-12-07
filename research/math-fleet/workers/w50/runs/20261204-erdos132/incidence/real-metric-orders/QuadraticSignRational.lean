import QuadraticSignDenominator
import QuadraticSignMap

namespace Erdos132.QuadraticSignRational
open QuadraticSignMap

private def Fits (x y : ℚ) (n : ℕ) : Prop :=
  0<n ∧ ∃a b : ℤ,(n:ℚ)*x=a ∧ (n:ℚ)*y=b

private theorem clear_one (x : ℚ) : (x.den:ℚ)*x=x.num := by
  have nz : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have h := (div_eq_iff nz).mp x.num_div_den
  simpa only [mul_comm] using h.symm

private theorem fits_some (x y : ℚ) : ∃n,Fits x y n := by
  refine ⟨x.den*y.den,Nat.mul_pos x.den_pos y.den_pos,x.num*(y.den:ℤ),y.num*(x.den:ℤ),?_,?_⟩
  · push_cast; linear_combination (y.den:ℚ)*clear_one x
  · push_cast; linear_combination (x.den:ℚ)*clear_one y

/-- The smallest common positive rational denominator is already primitive
at every prime, so no assumption of primitively presented coordinates
enters the norm-one specialization. -/
theorem primitive (p : ℕ) (prime : p.Prime) (x y : ℚ) :
    ∃c : ℕ, ∃a b : ℤ, 0<c ∧ (c:ℚ)*x=a ∧ (c:ℚ)*y=b ∧
      ¬((p:ℤ)∣a ∧ (p:ℤ)∣b ∧ (p:ℤ)∣(c:ℤ)) := by
  classical
  let existence := fits_some x y
  let c := Nat.find existence
  obtain ⟨cp,a,b,ax,by'⟩ := Nat.find_spec existence
  refine ⟨c,a,b,cp,ax,by',?_⟩
  rintro ⟨⟨A,hA⟩,⟨B,hB⟩,hc⟩
  change (p:ℤ)∣(c:ℤ) at hc
  obtain ⟨k,ck⟩ := Int.natCast_dvd_natCast.mp hc
  have pk : 0<k := by by_contra! h; have z : k=0 := by omega; rw [z,Nat.mul_zero] at ck; omega
  have nz : (p:ℚ)≠0 := by exact_mod_cast prime.ne_zero
  have fit : Fits x y k := by
    refine ⟨pk,A,B,?_,?_⟩
    · apply mul_left_cancel₀ nz
      change (c:ℚ)*x=(a:ℚ) at ax
      rw [ck,hA] at ax
      push_cast at ax
      simpa only [mul_assoc] using ax
    · apply mul_left_cancel₀ nz
      change (c:ℚ)*y=(b:ℚ) at by'
      rw [ck,hB] at by'
      push_cast at by'
      simpa only [mul_assoc] using by'
  have min : c≤k := Nat.find_min' existence fit
  have twice := Nat.mul_le_mul_right k prime.two_le
  omega

theorem norm_integer {x y : ℚ} {a b c d : ℤ} (ax : (c:ℚ)*x=a) (by' : (c:ℚ)*y=b)
    (unit : x^2+(d:ℚ)*y^2=1) : a^2+d*b^2=c^2 := by
  have q : (a:ℚ)^2+(d:ℚ)*(b:ℚ)^2=(c:ℚ)^2 := by
    rw [←ax,←by']
    linear_combination (c:ℚ)^2*unit
  exact_mod_cast q

/-- A single actual quadratic residue map works simultaneously for all
norm-one rational-coordinate rotations. Its construction is independent
of the chosen rational presentations and of the number of rotations. -/
theorem chart_signs {K : Type*} [Field K] [CharZero K] (d : ℕ) (sf : Squarefree d)
    (w : K) (root : w^2= -(d:K)) (basis : Independent w) :
    ∃ (p : ℕ) (_ : p.Prime) (A : Subring K) (φ : A →+* ZMod p), ∀x y : ℚ,
      x^2+(d:ℚ)*y^2=1 → ∃z : A,(z:K)=(x:K)+(y:K)*w ∧ (φ z=1 ∨ φ z= -1) := by
  have apply_chart (p : ℕ) (prime : p.Prime) (t : ZMod p) (ht : t^2= -(d:ZMod p))
      (square : t^2=(d:ZMod p)) (twice : 2*t=0)
      (den : ∀a b c : ℤ,a^2+(d:ℤ)*b^2=c^2→
        ¬((p:ℤ)∣a ∧ (p:ℤ)∣b ∧ (p:ℤ)∣c)→¬(p:ℤ)∣c) :
      ∃ (A : Subring K) (φ : A →+* ZMod p), ∀x y : ℚ,
        x^2+(d:ℚ)*y^2=1 → ∃z : A,(z:K)=(x:K)+(y:K)*w ∧ (φ z=1 ∨ φ z= -1) := by
    letI : Fact p.Prime := ⟨prime⟩
    let D : ℤ := d
    have hw : w^2= -(D:K) := by simpa [D] using root
    have ht' : t^2= -(D:ZMod p) := by simpa [D] using ht
    refine ⟨chart w t D hw ht',reduction w t D hw ht' basis,?_⟩
    intro x y unit
    obtain ⟨c,a,b,_,ax,by',prim⟩ := primitive p prime x y
    have ax' : ((c:ℤ):ℚ)*x=a := by simpa using ax
    have by'' : ((c:ℤ):ℚ)*y=b := by simpa using by'
    have norm := norm_integer (d:=D) ax' by'' (by simpa [D] using unit)
    have nz := den a b (c:ℤ) norm prim
    have residue : ((c:ℤ):ZMod p)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp nz
    have X := congrArg (fun j : ℚ => (j:K)) ax'
    have Y := congrArg (fun j : ℚ => (j:K)) by''
    dsimp only at X Y
    push_cast at X Y
    have coord : ((c:ℤ):K)*((x:K)+(y:K)*w)=(a:K)+(b:K)*w := by
      push_cast
      linear_combination X+w*Y
    exact signed hw ht' basis (by simpa [D] using square) twice a b (c:ℤ) residue coord norm
  by_cases one : d=1
  · subst d
    obtain ⟨A,f,sign⟩ := apply_chart 2 Nat.prime_two 1 (by decide) (by decide) (by decide)
      (fun a b c h prim => QuadraticSignDenominator.gaussian a b c (by simpa using h) prim)
    exact ⟨2,Nat.prime_two,A,f,sign⟩
  · obtain ⟨p,prime,pd⟩ := Nat.exists_prime_and_dvd one
    have pInt : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp prime
    have pdInt : (p:ℤ)∣(d:ℤ) := Int.natCast_dvd_natCast.mpr pd
    have once : ¬(p:ℤ)^2∣(d:ℤ) := by
      intro hi
      have cast : ((p*p:ℕ):ℤ)∣(d:ℤ) := by simpa only [Nat.cast_mul,pow_two] using hi
      exact (Nat.prime_iff.mp prime).not_isUnit (sf p (Int.natCast_dvd_natCast.mp cast))
    have zero : (d:ZMod p)=0 := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (d:ℤ) p).mpr pdInt
    obtain ⟨A,f,sign⟩ := apply_chart p prime 0 (by simp [zero]) (by simp [zero]) (by simp)
      (QuadraticSignDenominator.ramified (p:ℤ) (d:ℤ) · · · pInt pdInt once)
    exact ⟨p,prime,A,f,sign⟩

end Erdos132.QuadraticSignRational
#print axioms Erdos132.QuadraticSignRational.primitive
#print axioms Erdos132.QuadraticSignRational.chart_signs
