import Equivalence

namespace W9061577.LocalAllModuli

open W9061577.LocalCriterion W9061577.LocalEquivalence

def expression {R : Type*} [CommRing R] (n j : ℤ) (a c : R) : R :=
  (2*c+1)^3-(2*c+1)+6*(j:R)*(2*a+1-(j:R))^2-(target n j:R)

def modular (n j : ℤ) (R : Type*) [CommRing R] : Prop := ∃ a c : R, expression n j a c=0

private theorem prime_chart (n j : ℤ) (p k : ℕ) [Fact p.Prime] (h : solubleAt n j p) :
    modular n j (ZMod (p^(k+1))) := by
  let m:=p^(k+1)
  obtain ⟨z,r,hzr,par⟩ := h k
  have hh : (z:ZMod m)^3-(z:ZMod m)+6*(j:ZMod m)*(r:ZMod m)^2-(target n j:ZMod m)=0 := by
    have d : (m:ℤ) ∣ z^3-z+6*j*r^2-target n j := by simpa [m] using hzr
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr d
  by_cases hp : p=2
  · obtain ⟨hz,hr⟩ := par hp
    obtain ⟨a,ha⟩ : ∃ a : ℤ, 2*a+1-j=r := ⟨(j+r-1)/2,by omega⟩
    obtain ⟨c,hc⟩ : ∃ c : ℤ, 2*c+1=z := ⟨(z-1)/2,by omega⟩
    refine ⟨(a:ZMod m),(c:ZMod m),?_⟩
    have ha' : (2:ZMod m)*(a:ZMod m)+1-(j:ZMod m)=(r:ZMod m) := by
      simpa using congrArg (fun t : ℤ => (t : ZMod m)) ha
    have hc' : (2:ZMod m)*(c:ZMod m)+1=(z:ZMod m) := by
      simpa using congrArg (fun t : ℤ => (t : ZMod m)) hc
    simpa only [expression,ha',hc'] using hh
  · have hc : Nat.Coprime 2 m := by
      simpa [m] using Nat.coprime_pow_primes 1 (k+1) Nat.prime_two (Fact.out : p.Prime) (Ne.symm hp)
    have hi : (2:ZMod m)*(2:ZMod m)⁻¹=1 := by
      simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 2 hc
    let a:ZMod m := ((r:ZMod m)-1+(j:ZMod m))*(2:ZMod m)⁻¹
    let c:ZMod m := ((z:ZMod m)-1)*(2:ZMod m)⁻¹
    have ha : 2*a+1-(j:ZMod m)=(r:ZMod m) := by dsimp only [a]; linear_combination ((r:ZMod m)-1+(j:ZMod m))*hi
    have hc' : 2*c+1=(z:ZMod m) := by dsimp only [c]; linear_combination ((z:ZMod m)-1)*hi
    exact ⟨a,c,by simpa only [expression,ha,hc'] using hh⟩

private theorem map_modular {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n j : ℤ)
    (h : modular n j R) : modular n j S := by
  obtain ⟨a,c,h⟩ := h
  refine ⟨φ a,φ c,?_⟩
  have hh := congrArg φ h
  simpa [expression,map_ofNat] using hh

theorem all_modular (n j : ℤ) (h : ∀ (p : ℕ) [Fact p.Prime], divisorTest n j p)
    (m : ℕ) (hm : m≠0) : modular n j (ZMod m) := by
  refine Nat.recOnPosPrimePosCoprime (motive := fun v => v≠0 → modular n j (ZMod v))
    ?_ (fun h0 => (h0 rfl).elim) ?_ ?_ m hm
  · intro p e hp he _
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨k,rfl⟩ : ∃ k, e=k+1 := ⟨e-1,by omega⟩
    exact prime_chart n j p k ((integral_prime_powers_iff n j p).mpr (h p))
  · intro _
    exact ⟨0,0,Subsingleton.elim _ _⟩
  · intro a b ha hb hc ihA ihB _
    obtain ⟨x,y,hxy⟩ := ihA (by omega)
    obtain ⟨u,v,huv⟩ := ihB (by omega)
    exact map_modular (ZMod.chineseRemainder hc).symm.toRingHom n j ⟨(x,u),(y,v),Prod.ext hxy huv⟩

def sixP (a : ℤ) : ℤ := a*(a+1)*(2*a+1)
def pyr (a : ℤ) : ℤ := sixP a/6

private theorem sixP_eq (a : ℤ) : sixP a=6*pyr a := by
  have h : (6:ℤ) ∣ sixP a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
    have base : ∀ t : ZMod 6, t*(t+1)*(2*t+1)=0 := by decide
    simpa [sixP] using base (a:ZMod 6)
  unfold pyr
  rw [mul_comm 6,Int.ediv_mul_cancel h]

theorem expression_eq (n j a c : ℤ) :
    expression n j a c=24*(pyr a+pyr (j-a-1)+pyr c-n) := by
  calc
    _ = 4*(sixP a+sixP (j-a-1)+sixP c-6*n) := by simp only [expression, target,Int.cast_id,sixP]; ring
    _ = _ := by rw [sixP_eq a,sixP_eq (j-a-1),sixP_eq c]; ring

/-- Congruence solvability in the original integral square-pyramidal coordinates, with a+b+1=j. -/
def allCongruences (n j : ℤ) : Prop :=
  ∀ (m : ℕ) (_hm : 0 < m), ∃ a c : ℤ, (m : ℤ) ∣ pyr a + pyr (j-a-1) + pyr c - n

theorem from_divisor_tests (n j : ℤ)
    (h : ∀ (p : ℕ) [Fact p.Prime], divisorTest n j p) : allCongruences n j := by
  intro m hm
  let M:=24*m
  have hM : M≠0 := by dsimp [M]; omega
  have _ : NeZero M := ⟨hM⟩
  obtain ⟨x,y,hxy⟩ := all_modular n j h M hM
  let a : ℤ := x.val
  let c : ℤ := y.val
  have ha : (a:ZMod M)=x := by simp [a]
  have hc : (c:ZMod M)=y := by simp [c]
  have d : (M:ℤ) ∣ expression n j a c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
    simpa [expression,ha,hc] using hxy
  obtain ⟨v,hv⟩ := d
  rw [expression_eq] at hv
  change 24*(pyr a+pyr (j-a-1)+pyr c-n)=((24*m:ℕ):ℤ)*v at hv
  push_cast at hv
  exact ⟨a,c,v,by nlinarith only [hv]⟩

/-- At a nonzero signed midpoint, one ordinary cubic root test is necessary and sufficient
for every congruence in the original integer-valued problem. -/
theorem single_modulus_iff (n j : ℤ) (hj : j≠0) :
    allCongruences n j ↔ ∃ z : ℤ, j ∣ z^3-z-24*n := by
  constructor
  · intro h
    have hpos : 0<j.natAbs := Int.natAbs_pos.mpr hj
    obtain ⟨a,c,w,hw⟩ := h j.natAbs hpos
    have hd : j ∣ (j.natAbs:ℤ) := by
      rw [Int.natCast_natAbs]
      rcases le_or_gt 0 j with hpos|hneg
      · rw [abs_of_nonneg hpos]
      · rw [abs_of_neg hneg]
        exact dvd_neg.mpr (dvd_refl j)
    have hx : j ∣ expression n j a c := by
      rw [expression_eq,hw]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd w) 24
    exact ⟨2*c+1,necessary_divisor (24*n) j (2*a+1-j) (2*c+1) j (dvd_refl _)
      (by simpa [expression,target] using hx)⟩
  · rintro ⟨z,hz⟩
    exact from_divisor_tests n j fun p _ hp => ⟨z,dvd_trans hp hz⟩

end W9061577.LocalAllModuli
