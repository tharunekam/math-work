import ThreePrimeField81Transfer
import ThirtyStarSieve
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace Erdos132.ThreePrimeBalance

/-- Specializing a primitive thirtieth root in characteristic three gives
the negative of a primitive fifth root. This works in an arbitrary residue
field, without choosing an identification of a finite subfield. -/
theorem reduce_thirtieth {R K : Type*} [CommRing R] [Field K]
    (emb : R →+* ℂ) (inj : Function.Injective emb) (red : R →+* K)
    (w : R) (primitive : IsPrimitiveRoot (emb w) 30) (three : (3:K)=0) :
    let x := -red w
    x^4+x^3+x^2+x+1=0 ∧ x≠1 := by
  let z := emb w
  have small (k : ℕ) (pos : 0<k) (lim : k<30) : z^k≠1 := by
    intro h
    have dv := primitive.dvd_of_pow_eq_one k h
    exact (not_le_of_gt lim) (Nat.le_of_dvd pos dv)
  have minus : z^15 = -1 := by
    have h30 : z^30=1 := primitive.pow_eq_one
    have h : (z^15-1)*(z^15+1)=0 := by linear_combination h30
    have c := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (small 15 (by decide) (by decide)))
    linear_combination c
  have m3 : z^3+1≠0 := by
    intro h
    apply small 6 (by decide) (by decide)
    linear_combination (z^3-1)*h
  have geom : 1-z^3+z^6-z^9+z^12=0 := by
    have p : (z^3+1)*(1-z^3+z^6-z^9+z^12)=0 := by linear_combination minus
    exact (mul_eq_zero.mp p).resolve_left m3
  have integral : 1-w^3+w^6-w^9+w^12=0 := by
    apply inj
    simpa only [map_add,map_sub,map_one,map_zero,map_pow,z] using geom
  let x := -red w
  have residue : 1+x^3+x^6+x^9+x^12=0 := by
    have r := congrArg red integral
    simp only [map_add,map_sub,map_one,map_pow,map_zero] at r
    dsimp [x]
    linear_combination r
  have cube : (x^4+x^3+x^2+x+1)^3=0 := by
    linear_combination residue+
      (x+2*x^2+3*x^3+5*x^4+6*x^5+6*x^6+6*x^7+5*x^8+3*x^9+2*x^10+x^11)*three
  have fifth : x^4+x^3+x^2+x+1=0 := by
    by_contra h
    exact (pow_ne_zero 3 h) cube
  refine ⟨fifth,?_⟩
  intro one
  rw [one] at fifth
  apply (one_ne_zero : (1:K)≠0)
  linear_combination 2*three-fifth

private theorem mod80 {K : Type*} [Field K] {g : K} (nz : g≠0) (root : g^80=1) (k : ℤ) :
    g ^ ((k%80).toNat) = g^k := by
  have coe : (((k%80).toNat : ℕ):ℤ)=k%80 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have cast : g^(80:ℤ)=1 := by exact_mod_cast root
  calc
    _ = g^(k%80) := by rw [←zpow_natCast,coe]
    _ = g^(k%80+80*(k/80)) := by rw [zpow_add₀ nz,zpow_mul,cast,one_zpow,mul_one]
    _ = _ := congrArg (fun a : ℤ => g^a) (Int.emod_add_mul_ediv k 80)

/-- The reduction of each signed thirtieth-root exponent uses precisely
the published logarithm base 2+x in the group of order 80. -/
theorem signed_exponent {K : Type*} [Field K] (x : K) (three : (3:K)=0)
    (fifth : x^4+x^3+x^2+x+1=0) (different : x≠1) (j : ℤ) :
    (-x)^j = (2+x)^(logZeta j) := by
  let g := 2+x
  have ord : orderOf g=80 := actual_order x three fifth different
  have per : g^80=1 := by rw [←ord]; exact pow_orderOf_eq_one g
  have nz : g≠0 := by intro h; simpa [h] using per
  have v : g^(72:ℤ) = -x := by exact_mod_cast actual_minus_fifth x three fifth
  change (-x)^j=g^((72*j)%80).toNat
  rw [←v,←zpow_mul]
  exact (mod80 nz per (72*j)).symm

/-- Relate the actual 30-gon ordered triples to the independent F81 table.
The first pair list is in the real/complex chart order; the second is in
the residue-field discrete logarithm order. -/
theorem signed_pair_in_table {j k : ℤ} {s : ℕ}
    (h : (j,k,s) ∈ Erdos132.ThirtyStarSieve.eight) :
    (logZeta j,logZeta k)∈exceptional := by
  have rows : Erdos132.ThirtyStarSieve.eight.all
      (fun a => exceptional.contains (logZeta a.1,logZeta a.2.1)) = true := by decide +kernel
  simpa using List.all_eq_true.mp rows (j,k,s) h

end Erdos132.ThreePrimeBalance

#print axioms Erdos132.ThreePrimeBalance.reduce_thirtieth
#print axioms Erdos132.ThreePrimeBalance.signed_exponent
#print axioms Erdos132.ThreePrimeBalance.signed_pair_in_table
