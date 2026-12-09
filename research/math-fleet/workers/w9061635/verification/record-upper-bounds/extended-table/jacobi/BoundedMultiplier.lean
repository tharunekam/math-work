import ForwardDenominator

namespace WilsonOneSided
open Finset

/-- An arbitrary sufficiently large reciprocal mass yields a one-sided
small multiplier for every unit D, with all distinct prime coordinates
zero or one. The inverse coordinate is reduced to an ordinary numerator
between 1 and p−1 before the real subset-sum theorem is used. -/
theorem bounded_multiplier {K D : ℕ} (hK : 2 ≤ K) (Dpos : 0 < D)
    (B : Finset ℕ) (prime : ∀ p ∈ B,p.Prime) (large : ∀ p ∈ B,K < p)
    (units : ∀ p ∈ B,¬p ∣ D) (mass : ((K:ℝ)+1)^2*((K:ℝ)+2) < ∑ p ∈ B,1/(p:ℝ)) :
    ∃ j : ℕ, 0 < j ∧ K*j ≤ (∏ p ∈ B,p) ∧ ∀ p ∈ B,p ∣ (j*D-1)*(j*D) := by
  classical
  let M := ∏ p ∈ B,p
  let c := fun p => ∏ t ∈ B.erase p,t
  have Mpos : 0 < M := Finset.prod_pos (fun p hp => (prime p hp).pos)
  have factor {p : ℕ} (hp : p ∈ B) : p*c p=M := by
    change p*(∏ t ∈ B.erase p,t)=∏ t ∈ B,t
    nth_rw 2 [←Finset.insert_erase hp]
    rw [Finset.prod_insert (Finset.notMem_erase _ _)]
  have coordinates : ∀ p : ℕ,∃ a : ℕ,p ∈ B → 0 < a ∧ a < p ∧
      (a*c p*D:ℕ) ≡ 1 [MOD p] := by
    intro p
    by_cases hp : p ∈ B
    · letI : Fact p.Prime := ⟨prime p hp⟩
      have d0 : (D:ZMod p) ≠ 0 := fun eq => units p hp ((ZMod.natCast_eq_zero_iff _ _).mp eq)
      have c0 : (c p:ZMod p) ≠ 0 := by
        dsimp [c]
        push_cast
        apply Finset.prod_ne_zero_iff.mpr
        intro t ht eq
        have div := (ZMod.natCast_eq_zero_iff t p).mp eq
        have same := (Nat.prime_dvd_prime_iff_eq (prime p hp)
          (prime t (Finset.mem_of_mem_erase ht))).mp div
        exact (Finset.mem_erase.mp ht).1 same.symm
      let z : ZMod p := ((c p:ZMod p)*(D:ZMod p))⁻¹
      have nz : z ≠ 0 := inv_ne_zero (mul_ne_zero c0 d0)
      have cast := ZMod.natCast_zmod_val z
      have zpos : 0 < z.val := by
        by_contra! h
        have zz : z.val=0 := by omega
        rw [zz,Nat.cast_zero] at cast
        exact nz cast.symm
      refine ⟨z.val,fun _ => ⟨zpos,ZMod.val_lt z,?_⟩⟩
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      rw [cast,mul_assoc]
      exact inv_mul_cancel₀ (mul_ne_zero c0 d0)
    · exact ⟨1,fun h => (hp h).elim⟩
  choose a good using coordinates
  obtain ⟨U,sub,_,z,hpos,hsmall⟩ :=
    forward_sum_of_reciprocal_mass hK B a prime large
      (fun p hp => ⟨(good p hp).1,(good p hp).2.1⟩) mass
  let A := fun p => a p*c p
  have scale (p : ℕ) (hp : p ∈ U) : (A p:ℝ)=(M:ℝ)*((a p:ℝ)/p) := by
    have pp : 0 < (p:ℝ) := by exact_mod_cast (prime p (sub hp)).pos
    have eq : (p:ℝ)*(c p:ℝ)=(M:ℝ) := by exact_mod_cast factor (sub hp)
    dsimp [A]
    push_cast
    rw [←eq]
    field_simp
    <;> ring
  obtain ⟨j,jpos,bound,eq⟩ := clear_forward_denominator U (fun p => (a p:ℝ)/p) A
    (by omega : 0<K) Mpos scale z hpos hsmall
  refine ⟨j,jpos,bound,?_⟩
  intro p hp
  have largeJD : 1 ≤ j*D := Nat.mul_pos jpos Dpos
  apply prime_coordinate_transfer (Finset.dvd_prod_of_mem id hp) z eq largeJD
  letI : Fact p.Prime := ⟨prime p hp⟩
  have off (u : ℕ) (hu : u ∈ U) (ne : u ≠ p) : ((A u*D:ℕ):ZMod p)=0 := by
    have member : p ∈ B.erase u := Finset.mem_erase.mpr ⟨ne.symm,hp⟩
    have d : p ∣ c u := Finset.dvd_prod_of_mem id member
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
  have sumcast : (((∑ u ∈ U,A u)*D:ℕ):ZMod p)=∑ u ∈ U,((A u*D:ℕ):ZMod p) := by
    simp only [Finset.sum_mul,Nat.cast_sum]
  by_cases incl : p ∈ U
  · right
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [sumcast,Finset.sum_eq_single p (fun u hu ne => off u hu ne) (by simp [incl])]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (good p hp).2.2
  · left
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [sumcast,Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro u hu
    exact off u hu (fun e => incl (e ▸ hu))

#print axioms bounded_multiplier
end WilsonOneSided
