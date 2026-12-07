import PrimeChordResidue

namespace Erdos132.PrimeChordIntegral
open Polynomial Erdos132.PrimeChordResidue
open scoped ComplexConjugate
variable {p : ℕ} [hp : Fact p.Prime] {z : ℂ}

noncomputable def coords (z : ℂ) : Subalgebra ℤ ℂ := (aeval z : ℤ[X] →ₐ[ℤ] ℂ).range

theorem generator (z : ℂ) : z∈coords z := ⟨X,aeval_X⟩

theorem sum_inverse (hz : IsPrimitiveRoot z p) {k : ℕ} (pos : 0<k) (small : k<p) :
    ∃v∈coords z, aeval z (geom k)*v=1 := by
  let e : ZMod p:=k
  have nzero : e≠0 := by
    intro eq
    have val:=congrArg ZMod.val eq
    simp [e,ZMod.val_natCast,Nat.mod_eq_of_lt small] at val
    omega
  let s : ℕ:=e⁻¹.val
  have inv : (s : ZMod p)=e⁻¹ := ZMod.natCast_zmod_val _
  have congr : (k*s)%p=1 := by
    have eq : (k*s : ℕ) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by
      push_cast;change e*(s:ZMod p)=1;rw [inv,mul_inv_cancel₀ nzero])
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hp.out.one_lt] using eq
  have power : (z^k)^s=z := by
    rw [←pow_mul]
    calc
      z^(k*s)=z^((k*s)%p+p*((k*s)/p)) := by rw [Nat.mod_add_div]
      _=z := by simp [pow_add,pow_mul,hz.pow_eq_one,congr]
  let v : ℂ:=aeval (z^k) (geom s)
  have vm : v∈coords z := by
    refine ⟨(geom s).comp (X^k),?_⟩
    simp [v,aeval_def,eval₂_comp']
  have nz : z-1≠0 := sub_ne_zero.mpr (by simpa using hz.pow_ne_one_of_pos_of_lt Nat.zero_lt_one hp.out.one_lt)
  refine ⟨v,vm,mul_right_cancel₀ nz ?_⟩
  calc
    aeval z (geom k)*v*(z-1)=v*(aeval z (geom k)*(z-1)) := by ring
    _=v*(z^k-1) := by rw [geom_at]
    _=(z^k)^s-1 := geom_at s (z^k)
    _=1*(z-1) := by rw [power,one_mul]

noncomputable def reducedChord (z : ℂ) (p k : ℕ) : ℂ :=
  -(aeval z (geom k))^2 * (z^(p-1))^k

theorem in_ring (z : ℂ) (p k : ℕ) : reducedChord z p k∈coords z :=
  (coords z).mul_mem ((coords z).neg_mem ((coords z).pow_mem ⟨geom k,rfl⟩ 2))
    ((coords z).pow_mem ((coords z).pow_mem (generator z) _) _)

theorem chord_formula (hz : IsPrimitiveRoot z p) (k : ℕ) :
    (1-z^k)*conj (1-z^k)=(z-1)^2*reducedChord z p k := by
  have un := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hp.out.ne_zero
  have nz : z≠0 := by intro e;simp [e] at un
  have inv : z^(p-1)=z⁻¹ := by
    apply mul_right_cancel₀ nz
    rw [←pow_succ,Nat.sub_add_cancel (by have:=hp.out.two_le;omega),hz.pow_eq_one,inv_mul_cancel₀ nz]
  simp only [map_sub,map_one,map_pow,←Complex.inv_eq_conj un,reducedChord,inv,inv_pow]
  field_simp
  linear_combination (z^k-1 + aeval z (geom k)*(z-1)) * (geom_at k z)

theorem from_three (hz : IsPrimitiveRoot z p) {i j : ℕ} (positive : 0<i) (order : i<j) (small : j<p)
    (x : ℂ) (a b c : ℕ)
    (one : (x-1)*conj (x-1)=(1-z^a)*conj (1-z^a))
    (two : (x-z^i)*conj (x-z^i)=(1-z^b)*conj (1-z^b))
    (three : (x-z^j)*conj (x-z^j)=(1-z^c)*conj (1-z^c)) :
    ∃F : ℤ[X], aeval z F=x := by
  obtain ⟨vI,mi,ui⟩:=sum_inverse hz positive (by omega:i<p)
  obtain ⟨vJ,mj,uj⟩:=sum_inverse hz (by omega:0<j) small
  obtain ⟨vK,mk,uk⟩:=sum_inverse hz (by omega:0<j-i) (by omega:j-i<p)
  let U:=reducedChord z p
  let y:=z^j*vK*((U b-U a)*vI-(U c-U a)*vJ)
  have mem : y∈coords z := (coords z).mul_mem
    ((coords z).mul_mem ((coords z).pow_mem (generator z) _) mk)
    ((coords z).sub_mem ((coords z).mul_mem ((coords z).sub_mem (in_ring z p _) (in_ring z p _)) mi)
      ((coords z).mul_mem ((coords z).sub_mem (in_ring z p _) (in_ring z p _)) mj))
  have un:=Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hp.out.ne_zero
  have nz : z≠0 := by intro e;simp [e] at un
  have dz : z-1≠0:=sub_ne_zero.mpr (by simpa using hz.pow_ne_one_of_pos_of_lt Nat.zero_lt_one hp.out.one_lt)
  have difference (t e : ℕ) (atSite : (x-z^t)*conj (x-z^t)=(1-z^e)*conj (1-z^e)) :
      (z^t-1)*(x-z^t*conj x)=z^t*(z-1)^2*(U e-U a) := by
    have zeroEq:=one
    rw [chord_formula hz] at zeroEq atSite
    simp only [map_sub,map_one,map_pow,←Complex.inv_eq_conj un,inv_pow] at zeroEq atSite
    unfold U
    field_simp [nz] at atSite
    linear_combination atSite - z^t*zeroEq
  have line (t e : ℕ) (v : ℂ) (unit : aeval z (geom t)*v=1)
      (atSite : (x-z^t)*conj (x-z^t)=(1-z^e)*conj (1-z^e)) :
      x-z^t*conj x=z^t*(z-1)*(U e-U a)*v := by
    have d:=difference t e atSite
    rw [←geom_at t z] at d
    apply mul_left_cancel₀ dz
    linear_combination v*d - (z-1)*(x-z^t*conj x)*unit
  have iL:=line i b vI ui two
  have jL:=line j c vJ uj three
  have step : z^i*z^(j-i)=z^j := by rw [←pow_add,Nat.add_sub_of_le order.le]
  have kL : (z^j-z^i)*vK=z^i*(z-1) := by
    have h:=geom_at (j-i) z
    linear_combination -z^i*vK*h + z^i*(z-1)*uk + vK*step.symm
  have endEq : x=y := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ nz) dz)
    dsimp [y]
    linear_combination z^j*vK*iL - z^i*vK*jL - x*kL
  exact endEq.symm ▸ mem

end Erdos132.PrimeChordIntegral
#print axioms Erdos132.PrimeChordIntegral.sum_inverse
#print axioms Erdos132.PrimeChordIntegral.chord_formula
#print axioms Erdos132.PrimeChordIntegral.from_three
