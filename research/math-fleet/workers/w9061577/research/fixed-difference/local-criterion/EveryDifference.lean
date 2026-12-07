import AllModuli
import CubicPair

namespace W9061577.LocalDifferences

open W9061577.LocalCriterion W9061577.LocalEquivalence W9061577.LocalAllModuli
open W9061577.DifferenceValues

def residual {R : Type*} [CommRing R] (n r : ℤ) (j z : R) : R :=
  z^3-z+2*j^3+(6*(r:R)^2-2)*j-24*(n:R)

def indexed {R : Type*} [CommRing R] (n r : ℤ) (a c : R) : R :=
  residual n r (2*a+1-(r:R)) (2*c+1)

def hasIndices (n r : ℤ) (R : Type*) [CommRing R] : Prop := ∃ a c : R, indexed n r a c=0

private theorem small_two (n r : ℤ) (k : ℕ) : hasIndices n r (ZMod (2^(k+1))) := by
  let m:=2^(k+1)
  obtain ⟨s,hs|hs⟩ : ∃ s : ℤ, r=2*s ∨ r=2*s+1 := ⟨r/2,by omega⟩
  · subst r
    obtain ⟨z,u,q,hz,hq⟩ := two_chart (3*n-3*s^2) k
    have hh : (m:ℤ) ∣ indexed n (2*s) s (2*u) := by
      refine ⟨8*q,?_⟩
      subst z
      simp only [indexed,residual,Int.cast_id]
      dsimp [m]; push_cast
      linear_combination hq
    refine ⟨(s:ZMod m),((2*u:ℤ):ZMod m),?_⟩
    simpa [indexed,residual] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hh
  · subst r
    obtain ⟨z,u,q,hz,hq⟩ := two_chart (3*n) k
    have hh : (m:ℤ) ∣ indexed n (2*s+1) s (2*u) := by
      refine ⟨8*q,?_⟩
      subst z
      simp only [indexed,residual,Int.cast_id]
      dsimp [m]; push_cast
      linear_combination hq
    refine ⟨(s:ZMod m),((2*u:ℤ):ZMod m),?_⟩
    simpa [indexed,residual] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hh

private theorem odd_indices (n r j z : ℤ) (p k : ℕ) (hp : p.Prime) (hodd : p≠2)
    (hh : (p:ℤ)^(k+1) ∣ residual n r j z) : hasIndices n r (ZMod (p^(k+1))) := by
  let m:=p^(k+1)
  have hc : Nat.Coprime 2 m := by
    simpa [m] using Nat.coprime_pow_primes 1 (k+1) Nat.prime_two hp (Ne.symm hodd)
  have hi : (2:ZMod m)*(2:ZMod m)⁻¹=1 := by
    simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 2 hc
  let a:ZMod m := ((j:ZMod m)-1+(r:ZMod m))*(2:ZMod m)⁻¹
  let c:ZMod m := ((z:ZMod m)-1)*(2:ZMod m)⁻¹
  have ha : 2*a+1-(r:ZMod m)=(j:ZMod m) := by dsimp only [a]; linear_combination ((j:ZMod m)-1+(r:ZMod m))*hi
  have hz : 2*c+1=(z:ZMod m) := by dsimp only [c]; linear_combination ((z:ZMod m)-1)*hi
  refine ⟨a,c,?_⟩
  have dd : (m:ℤ) ∣ residual n r j z := by simpa [m] using hh
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr dd
  simpa [indexed,ha,hz,residual] using he

private theorem large_fiber (n r : ℤ) (p k : ℕ) [Fact p.Prime] (hp : 3<p) :
    ∃ j z : ℤ, (p:ℤ)^(k+1) ∣ residual n r j z := by
  have h2 : (2:ZMod p)≠0 := by
    intro h
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).mp (by simpa using h)
    have hle := Int.le_of_dvd (by decide : 0<(2:ℤ)) d
    omega
  have h3 : (3:ZMod p)≠0 := by
    intro h
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).mp (by simpa using h)
    have hle := Int.le_of_dvd (by decide : 0<(3:ℤ)) d
    omega
  obtain ⟨x,y,hxy⟩ := cubic_plus_cubic (24*(n:ZMod p)) 2 (6*(r:ZMod p)^2-2) h2 h2 h3
  let J : ℤ := y.val
  let t : ℤ := 24*n-2*J^3-(6*r^2-2)*J
  have hJ : (J:ZMod p)=y := by simp [J]
  have hx : x^3-x=(t:ZMod p) := by
    dsimp [t]; push_cast; rw [hJ]
    unfold W9061577.DifferenceValues.f at hxy
    linear_combination hxy
  obtain ⟨z,hz,hd⟩ : ∃ z : ZMod p, z^3-z=(t:ZMod p) ∧ 3*z^2-1≠0 := by
    by_cases h : 3*x^2-1=0
    · obtain ⟨hy,hd⟩ := simple_partner x h
      exact ⟨-2*x,hy.trans hx,by rw [hd]; exact h3⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨Z,w,hw⟩ := simple_lift p t z hz hd k
  refine ⟨J,Z,w,?_⟩
  dsimp [t] at hw
  simp only [residual,Int.cast_id]
  linear_combination hw

private theorem every_prime (n r : ℤ) (p k : ℕ) (hp : p.Prime) :
    hasIndices n r (ZMod (p^(k+1))) := by
  by_cases h2 : p=2
  · subst p; exact small_two n r k
  by_cases h3 : p=3
  · subst p
    obtain ⟨z,q,hq⟩ := three_chart (8*n) k
    apply odd_indices n r 0 z 3 k hp h2
    exact ⟨q,by simp only [residual,Int.cast_id]; linear_combination hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,z,h⟩ := large_fiber n r p k (by have := hp.two_le; omega)
  exact odd_indices n r j z p k hp h2 h

private theorem mapped {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n r : ℤ)
    (h : hasIndices n r R) : hasIndices n r S := by
  obtain ⟨a,c,h⟩ := h
  exact ⟨φ a,φ c,by simpa [indexed,residual,map_ofNat] using congrArg φ h⟩

theorem modular_indices (n r : ℤ) (m : ℕ) (hm : m≠0) : hasIndices n r (ZMod m) := by
  refine Nat.recOnPosPrimePosCoprime (motive := fun v => v≠0 → hasIndices n r (ZMod v))
    ?_ (fun h0 => (h0 rfl).elim) ?_ ?_ m hm
  · intro p e hp he _
    obtain ⟨k,rfl⟩ : ∃ k, e=k+1 := ⟨e-1,by omega⟩
    exact every_prime n r p k hp
  · intro _
    exact ⟨0,0,Subsingleton.elim _ _⟩
  · intro a b ha hb hc ihA ihB _
    obtain ⟨x,y,hxy⟩ := ihA (by omega)
    obtain ⟨u,v,huv⟩ := ihB (by omega)
    exact mapped (ZMod.chineseRemainder hc).symm.toRingHom n r ⟨(x,u),(y,v),Prod.ext hxy huv⟩

private theorem indexed_eq (n r a c : ℤ) :
    indexed n r a c=24*(pyr a+pyr (a-r)+pyr c-n) := by
  have hh := expression_eq n (2*a+1-r) a c
  rw [show 2*a+1-r-a-1=a-r by ring] at hh
  rw [←hh]
  simp only [indexed,residual,expression,W9061577.LocalEquivalence.target,Int.cast_id]
  ring

/-- Every target is attained modulo every positive modulus by three square-pyramidal summands
whose first two integer indices have any prescribed difference. -/
theorem every_difference_modulus (n r : ℤ) (m : ℕ) (hm : 0<m) :
    ∃ a c : ℤ, (m:ℤ) ∣ pyr a+pyr (a-r)+pyr c-n := by
  let M:=24*m
  have hM : M≠0 := by dsimp [M]; omega
  have _ : NeZero M := ⟨hM⟩
  obtain ⟨x,y,hxy⟩ := modular_indices n r M hM
  let a : ℤ := x.val
  let c : ℤ := y.val
  have ha : (a:ZMod M)=x := by simp [a]
  have hc : (c:ZMod M)=y := by simp [c]
  have d : (M:ℤ) ∣ indexed n r a c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
    simpa [indexed,residual,ha,hc] using hxy
  obtain ⟨w,hw⟩ := d
  rw [indexed_eq] at hw
  change 24*(pyr a+pyr (a-r)+pyr c-n)=((24*m:ℕ):ℤ)*w at hw
  push_cast at hw
  exact ⟨a,c,w,by nlinarith only [hw]⟩

end W9061577.LocalDifferences
