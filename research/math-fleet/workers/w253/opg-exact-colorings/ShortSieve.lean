import Mathlib

namespace OMA.EricksonBoundary

/-- Four singleton obstructions cannot cover five candidates. -/
theorem avoid_candidates (k : Nat) (bad : Fin k → Fin (k+1) → Prop)
    (unique : ∀ q i j, bad q i → bad q j → i = j) :
    ∃ j, ∀ q, ¬bad q j := by
  classical
  by_contra! all
  choose assign blocked using all
  have inj : Function.Injective assign := by
    intro i j eq
    apply unique (assign j) i j
    · simpa only [eq] using blocked i
    · exact blocked j
  have h := Fintype.card_le_of_injective assign inj
  simp at h

/-- Solve one congruence modulo the common factor. -/
theorem initial_residue {p M : Nat} (hM : 0 < M) (cop : p.Coprime M) (r m : Nat) :
    ∃ h < M, Nat.ModEq M (r+p*h+2) m := by
  letI : NeZero M := ⟨hM.ne'⟩
  let u := ZMod.unitOfCoprime p cop
  let x : ZMod M := (↑(u⁻¹) : ZMod M) * ((m : ZMod M)-r-2)
  refine ⟨x.val, x.val_lt, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  change (r : ZMod M) + (u : ZMod M) * ((↑(u⁻¹) : ZMod M) * _) + 2 = _
  rw [← mul_assoc]
  simp <;> ring

/-- A prime outside the common modulus can forbid only one of five
consecutive adjustments. All quantities in the display live in ZMod q. -/
theorem bad_unique {q p M r m h n : Nat} (prime : Nat.Prime q) (h5 : n ≤ q)
    (qp : ¬q ∣ p) (qM : ¬q ∣ M) (i j : Fin n)
    (hi : (r : ZMod q) + p*(h+M*(i.val : ZMod q))+1 = m)
    (hj : (r : ZMod q) + p*(h+M*(j.val : ZMod q))+1 = m) : i=j := by
  letI : Fact q.Prime := ⟨prime⟩
  have pn : (p : ZMod q) ≠ 0 := by
    simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using qp
  have mn : (M : ZMod q) ≠ 0 := by
    simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using qM
  have eq : (p : ZMod q)*M*(i.val : ZMod q) = (p : ZMod q)*(M : ZMod q)*(j.val : ZMod q) := by
    linear_combination hi - hj
  have sm := (ZMod.natCast_eq_natCast_iff i.val j.val q).mp
    (mul_left_cancel₀ (mul_ne_zero pn mn) eq)
  apply Fin.ext
  have li : i.val < q := lt_of_lt_of_le i.isLt h5
  have lj : j.val < q := lt_of_lt_of_le j.isLt h5
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt li, Nat.mod_eq_of_lt lj] using sm

#print axioms avoid_candidates
#print axioms initial_residue
#print axioms bad_unique

/-- Pick a short arithmetic progression representative. Primes already
dividing M are controlled by the shared base congruence. -/
theorem sieve_candidates {p M k : Nat} (pos : 0 < M) (cop : p.Coprime M)
    (Q : Fin k → Nat) (prime : ∀ t, (Q t).Prime)
    (size : ∀ t, k+1 ≤ Q t) (fresh : ∀ t, ¬Q t ∣ p) (r m : Nat) :
    ∃ h < (k+1)*M, Nat.ModEq M (r+p*h+2) m ∧
      ∀ t, ¬Q t ∣ M → ¬Nat.ModEq (Q t) (r+p*h+1) m := by
  obtain ⟨h0,hlt,base⟩ := initial_residue pos cop r m
  let bad (t : Fin k) (j : Fin (k+1)) :=
    ¬Q t ∣ M ∧ Nat.ModEq (Q t) (r+p*(h0+M*j.val)+1) m
  have uniq : ∀ t i j, bad t i → bad t j → i=j := by
    intro t i j hi hj
    have ei := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hi.2
    have ej := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hj.2
    push_cast at ei ej
    exact bad_unique (prime t) (size t) (fresh t) hi.1 i j ei ej
  obtain ⟨j,ok⟩ := avoid_candidates k bad uniq
  refine ⟨h0+M*j.val,?_,?_,fun t hM h => ok t ⟨hM,h⟩⟩
  · have le := Nat.mul_le_mul_left M (show j.val ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k M]
    omega
  · have shift : Nat.ModEq M (h0+M*j.val) h0 := by
      rw [Nat.add_comm]
      exact Nat.ModEq.modulus_mul_add
    exact (((shift.mul_left p).add_left r).add_right 2).trans base

#print axioms sieve_candidates

end OMA.EricksonBoundary
