module

public import NumericHeight
import all CollisionCount
public import LocalCriterion
public import QuadraticLower
import all LocalCriterion
import all Positive
import all QuadraticLower

public section

namespace A154258.PeriodCount

/-- The exact table of exceptional odd primes and admissible index residues
in one class. The count of this table is the leading coefficient numerator. -/
noncomputable def residueTable (M r d : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.range (M+1)) ×ˢ (Finset.range d ×ˢ Finset.range d)).filter fun z =>
    z.1.Prime ∧ Odd z.1 ∧ z.1 ∣ M ∧ (Odd (Nat.fib z.2.1) ∨ Odd (Nat.fib z.2.2)) ∧
      z.1 + Nat.fib z.2.1 + Nat.fib z.2.2 ^ 2 ≡ r [MOD M]

private theorem mem_table {M r d p i j : ℕ} :
    (p,i,j) ∈ residueTable M r d ↔ p ≤ M ∧ i < d ∧ j < d ∧
      p.Prime ∧ Odd p ∧ p ∣ M ∧ (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧
      p + Nat.fib i + Nat.fib j ^ 2 ≡ r [MOD M] := by
  classical
  simp only [residueTable,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff]
  tauto

/-- On an unsupported residue the numerical sumset of the finite table
is exactly the represented set of the registered predicate, at every cutoff. -/
theorem through_table_eq {M r d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hperiod : ∀ i k : ℕ, Nat.fib (i+d*k) ≡ Nat.fib i [MOD 2*M])
    (hu : Criterion.Unsupported M r) (X : ℕ) :
    through d X (residueTable M r d) = representedThrough M r X := by
  classical
  have hmod (i : ℕ) : Nat.fib i ≡ Nat.fib (i%d) [MOD 2*M] := by
    have h := hperiod (i%d) (i/d)
    rwa [Nat.mod_add_div] at h
  have hodd (i : ℕ) : Odd (Nat.fib i) ↔ Odd (Nat.fib (i%d)) := by
    rw [Nat.odd_iff, Nat.odd_iff]
    have h := (hmod i).of_dvd (dvd_mul_right 2 M)
    exact ⟨fun e => Eq.trans h.symm e,fun e => Eq.trans h e⟩
  have hsum (p s t : ℕ) : p + Nat.fib s + Nat.fib t ^ 2 ≡
      p + Nat.fib (s%d) + Nat.fib (t%d) ^ 2 [MOD M] :=
    (((hmod s).of_dvd (dvd_mul_left M 2)).add_left p).add
      (((hmod t).of_dvd (dvd_mul_left M 2)).pow 2)
  ext n
  rw [mem_through]
  change (n ≤ X ∧ _) ↔ n ∈ (Finset.range (X+1)).filter (fun n => n ≡ r [MOD M] ∧ Rep n)
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hn,p,s,t,hs,ht,hr,he⟩
    obtain ⟨_,_,_,hp,hpo,_,ho,hcon⟩ := mem_table.mp hr
    change p + Nat.fib s + Nat.fib t ^ 2 = n at he
    have hod := ho.imp (hodd s).mpr (hodd t).mpr
    exact ⟨hn, he ▸ ((hsum p s t).trans hcon),p,s,t,hp,hpo,hs,ht,hod,he⟩
  · rintro ⟨hn,hnr,p,s,t,hp,hpo,hs,ht,ho,he⟩
    have hcon : p + Nat.fib s + Nat.fib t ^ 2 ≡ r [MOD M] := he.symm ▸ hnr
    have hbad : ¬ p.Coprime M := fun hc => hu ⟨p,s,t,hc,hs,ht,ho,hcon⟩
    have hdiv := hp.dvd_iff_not_coprime.mpr hbad
    refine ⟨hn,p,s,t,hs,ht,mem_table.mpr ⟨Nat.le_of_dvd hM hdiv,Nat.mod_lt _ hd,Nat.mod_lt _ hd,
      hp,hpo,hdiv,ho.imp (hodd s).mp (hodd t).mp,(hsum p s t).symm.trans hcon⟩,he⟩

/-- Sharp leading term for the registered A154258 count, with explicit
integer errors and numerical thresholds, for any positive Fibonacci period
modulo 2M. The conclusion includes the empty-table case. -/
theorem unsupported_height_count {M r d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hperiod : ∀ i k : ℕ, Nat.fib (i+d*k) ≡ Nat.fib i [MOD 2*M])
    (hu : Criterion.Unsupported M r) (X : ℕ) (hX : height d (M+5) ≤ X) :
    ∃ k, height d k ≤ X ∧ X < height d (k+1) ∧
      2*(residueTable M r d).card*k^2 ≤ (representedThrough M r X).card + (M+1)*(d*k)*(32*M+64) ∧
      (representedThrough M r X).card ≤ 2*(residueTable M r d).card*k^2 + (residueTable M r d).card*(20*k+50) := by
  have hR : ∀ z ∈ residueTable M r d, z.2.1 < d ∧ z.2.2 < d := by
    rintro ⟨p,i,j⟩ hz
    obtain ⟨_,hi,hj,_⟩ := mem_table.mp hz
    exact ⟨hi,hj⟩
  have hP : ∀ z ∈ residueTable M r d, z.1 ≤ M := by
    rintro ⟨p,i,j⟩ hz
    exact (mem_table.mp hz).1
  have h := all_numerical_cutoffs d M X (residueTable M r d) hd hR hP hX
  rwa [through_table_eq hM hd hperiod hu] at h

end A154258.PeriodCount

#print axioms A154258.PeriodCount.through_table_eq
#print axioms A154258.PeriodCount.unsupported_height_count
