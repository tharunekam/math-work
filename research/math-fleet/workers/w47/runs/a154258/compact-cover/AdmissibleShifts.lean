module

public import Positive
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section
namespace A154258.Cluster

/-- A set of shifts in the input progression has no prime obstruction. -/
def Admissible (M r : ℕ) {k : ℕ} (X : Fin k → ℕ) : Prop :=
  ∀ p, p.Prime → ∃ n : ℕ, n ≡ r [MOD M] ∧ ∀ i, ¬ n ≡ X i [MOD p]

/-- A single supported shift in an input progression extends to arbitrarily
many distinct admissible shifts, all retaining the original squared term. -/
theorem admissible_fixed_square {M r a s t : ℕ} (hM : 0 < M)
    (ha : a.Coprime M) (hs : 1 < s)
    (odd : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
    (base : a + Nat.fib s + Nat.fib t ^ 2 ≡ r [MOD M]) (k : ℕ) :
    ∃ J : Fin k → ℕ, StrictMono J ∧ (∀ i, 1 < J i ∧
      (Odd (Nat.fib (J i)) ∨ Odd (Nat.fib t))) ∧
      StrictMono (fun i => Nat.fib (J i) + Nat.fib t ^ 2) ∧
      Admissible M r (fun i => Nat.fib (J i) + Nat.fib t ^ 2) := by
  classical
  let D := (2*M)*k.factorial
  have hd : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide) hM) k.factorial_pos
  have hmD : M ∣ D := (dvd_mul_left M 2).trans (dvd_mul_right (2*M) _)
  have h2D : 2 ∣ D := (dvd_mul_right 2 M).trans (dvd_mul_right (2*M) _)
  obtain ⟨T, hT, periodic⟩ := A154258.fib_period_multiple D hd.ne'
  let J (i : Fin k) := s + T * i.val
  let x := Nat.fib s + Nat.fib t ^ 2
  let X (i : Fin k) := Nat.fib (J i) + Nat.fib t ^ 2
  have inc : StrictMono J := fun _ _ h => Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left h hT) _
  have low (i : Fin k) : 1 < J i := by dsimp [J]; omega
  have con (i : Fin k) : X i ≡ x [MOD D] := (periodic s i.val).add_right _
  refine ⟨J,inc,fun i => ⟨low i,?_⟩,fun i j h => ?_,?_⟩
  · rcases odd with h | h
    · left
      rw [Nat.odd_iff] at h ⊢
      exact Eq.trans ((periodic s i.val).of_dvd h2D) h
    · exact Or.inr h
  · exact Nat.add_lt_add_right ((Nat.fib_lt_fib (low i)).2 (inc h)) _
  · obtain ⟨q,hq,hprime,qa⟩ := Nat.forall_exists_prime_gt_and_modEq D hM.ne' ha
    intro p hp
    by_cases divides : p ∣ D
    · refine ⟨q+x,(qa.add_right x).trans (by simpa only [x,Nat.add_assoc] using base),?_⟩
      intro i matchClass
      have hdiv := Nat.add_modEq_right_iff.mp (matchClass.trans ((con i).of_dvd divides))
      have same := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdiv
      have le := Nat.le_of_dvd hd divides
      omega
    · have pk : k < p := by
        by_contra! small
        exact divides ((Nat.dvd_factorial hp.pos small).trans (dvd_mul_left k.factorial _))
      let forbidden := Finset.univ.image (fun i : Fin k => X i % p)
      have card : forbidden.card < (Finset.range p).card := by
        calc
          forbidden.card ≤ k := Finset.card_image_le.trans_eq (by simp)
          _ < (Finset.range p).card := by simpa using pk
      obtain ⟨c,hrange,havoid⟩ := Finset.exists_mem_notMem_of_card_lt_card card
      have cop := (hp.coprime_iff_not_dvd.mpr (fun h => divides (h.trans hmD))).symm
      obtain ⟨n,hn,hc⟩ := Nat.chineseRemainder cop r c
      refine ⟨n,hn,?_⟩
      intro i bad
      apply havoid
      have eq : X i % p = c := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hrange)] using bad.symm.trans hc
      exact eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)

end A154258.Cluster

#print axioms A154258.Cluster.admissible_fixed_square
