module

public import Progression
public import PeriodicHoles

@[expose] public section
namespace A154258.Compact

def Shifts (ε : Nat) : Set Nat := {x | ∃ s t : Nat, 1 < s ∧ 1 < t ∧
  (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ x = Nat.fib s + (Nat.fib t)^2 ∧
  (1+x)%2 = ε}

def SunRep (n : Nat) : Prop := ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
  (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + (Nat.fib t)^2 = n

/-- A bounded cover of all shifts of a given input parity yields a progression
of genuine counterexamples of that parity, including beyond any finite prefix. -/
theorem progression_of_shift_cover {k ε : Nat} (he : ε < 2)
    (existsCover : ∃ D, PrimeConfig k D ∧ Covers Hits D (Shifts ε)) :
    ∃ b d : Nat, 5 ≤ b ∧ 0 < d ∧ ∀ j, (b+d*j)%2 = ε ∧ ¬SunRep (b+d*j) := by
  classical
  obtain ⟨D,cfg,cov⟩ := existsCover
  obtain ⟨z,M,oddM,pos,align⟩ := align_config cfg
  obtain ⟨r,par,cong⟩ : ∃ r, r%2=ε ∧ r ≡ z [MOD M] := by
    by_cases hz : z%2=ε
    · exact ⟨z,hz,Nat.ModEq.refl _⟩
    · obtain ⟨j,hj⟩ := oddM
      exact ⟨z+M,by omega,by simp [Nat.ModEq]⟩
  let P := D.image Prod.fst
  have local_mem (n p s t : Nat) (hclass : n ≡ r [MOD 2*M])
      (hp : p.Prime) (ho : Odd p) (hs : 1<s) (ht : 1<t)
      (odd : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
      (eqn : p + Nat.fib s + (Nat.fib t)^2 = n) : p ∈ P := by
    let x := Nat.fib s + (Nat.fib t)^2
    have ep : n%2=ε := Eq.trans (hclass.of_dvd (dvd_mul_right 2 M) : n%2 = r%2) par
    have px : p+x=n := by simpa [x,Nat.add_assoc] using eqn
    have hx : x ∈ Shifts ε := by
      refine ⟨s,t,hs,ht,odd,rfl,?_⟩
      obtain ⟨j,hj⟩ := ho
      omega
    obtain ⟨a,ha,hit⟩ := cov x hx
    have hrc : n ≡ a.2 [MOD a.1] :=
      ((hclass.of_dvd (dvd_mul_left M 2)).trans cong).of_dvd (align a ha).1 |>.trans (align a ha).2
    have ax : a.2 < a.1 := hit.2 ▸ Nat.mod_lt x hit.1
    have eq : x ≡ n [MOD a.1] := by
      change x%a.1 = n%a.1
      exact hit.2.trans (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt ax] using hrc.symm)
    have factor : a.1 ∣ p := by
      have hd := (Nat.modEq_iff_dvd' (by omega : x ≤ n)).mp eq
      rwa [show n-x=p by omega] at hd
    have same : a.1 = p := (Nat.prime_dvd_prime_iff_eq (cfg.2.1 a ha).1 hp).mp factor
    exact same ▸ Finset.mem_image_of_mem Prod.fst ha
  obtain ⟨b,d,hd,div,base,avoid⟩ :=
    A154258.Period.subprogression_of_local_cover (r := r) (M := 2*M) (by omega) P local_mem
  have evenStep : 2 ∣ d := (dvd_mul_right 2 M).trans div
  have evenBase : b%2=ε := Eq.trans (base.of_dvd (dvd_mul_right 2 M) : b%2 = r%2) par
  refine ⟨b+d*5,d,by omega,hd,?_⟩
  intro j
  have rew : b+d*5+d*j = b+d*(5+j) := by rw [Nat.mul_add, Nat.add_assoc]
  rw [rew]
  refine ⟨?_,avoid (5+j)⟩
  have even : 2 ∣ d*(5+j) := dvd_mul_of_dvd_left evenStep _
  exact Eq.trans (show (b+d*(5+j))%2 = b%2 by
    simpa only [Nat.ModEq, Nat.add_zero] using (Nat.ModEq.refl b).add even.modEq_zero_nat) evenBase

/-- If Sun's conjecture holds, for either parity and any fixed prime budget,
a single finite list of shifts defeats that budget at all sufficiently large inputs. -/
theorem eventually_many_divisors_of_sun (sun : ∀ n ≥ 5, SunRep n)
    (k ε : Nat) (he : ε < 2) :
    ∃ W : Finset Nat, (W : Set Nat) ⊆ Shifts ε ∧ ∃ N, ∀ n ≥ N,
      ∀ P : Finset Nat, P.card ≤ k → (∀ p ∈ P, p.Prime ∧ Odd p) →
      ∃ x ∈ W, x + 3 ≤ n ∧ ∀ p ∈ P, ¬ p ∣ n-x := by
  apply eventual_no_divisor_cover
  intro h
  obtain ⟨b,d,hb,_,fail⟩ := progression_of_shift_cover he h
  exact (fail 0).2 (by simpa using sun b hb)

end A154258.Compact

#print axioms A154258.Compact.progression_of_shift_cover
#print axioms A154258.Compact.eventually_many_divisors_of_sun
