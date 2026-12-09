prelude
import Support26407BCDEBeyond925RThirdConsequences

namespace Support26407BCDEBeyond925R740
open Force8191Euler Support26407PackingPhysical Support26407PackingMass
open Support26407PredecessorForcing Repeated41TailRows Support26407BCDEBeyond925RThirdConsequences

-- Strong induction as in the finite supplier factorization argument.
private theorem primeFactor (m : Nat) (hm : 1 < m) :
    ∃ p, PrimeDivisors p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : PrimeDivisors m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have witness : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro none
        apply hp
        refine ⟨hm, ?_⟩
        intro d hd
        by_cases one : d = 1
        · exact Or.inl one
        · exact Or.inr (Classical.byContradiction fun different =>
            none ⟨d, hd, one, different⟩)
      obtain ⟨d, hd, hn, hne⟩ := witness
      have hle := Nat.le_of_dvd (by omega : 0 < m) hd
      have hzero : d ≠ 0 := by
        intro h
        subst d
        simp at hd
        omega
      obtain ⟨p, prime, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, prime, Nat.dvd_trans hpd hd⟩

/-- A prime divisor of the odd cofactor of 740756237462 is ordinary. Since
none of the 37 known primes divides the cofactor, the 37-core Euler cutoff
forces the divisor to equal 370378118731 itself. -/
theorem force370378118731 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (r : 225618225631 ∈ V)
    (p : 740756237461 ∈ V) : 370378118731 ∈ V := by
  have b := Support26407BCDEBeyond925RForcing.force451236451261 h known r
  have sub : extension 740756237461 ⊆ V := add_known (add_known (add_known known r) b) p
  have part := split V (extension 740756237461) (by decide +kernel) sub
  obtain ⟨d,hd,divides⟩ := primeFactor 370378118731 (by decide)
  have two : d ≠ 2 := by
    intro eq
    exact (by decide : ¬ 2 ∣ 370378118731) (eq ▸ divides)
  have forty : d ≠ 41 := by
    intro eq
    exact (by decide : ¬ 41 ∣ 370378118731) (eq ▸ divides)
  have mem := h.child 740756237461 p d hd two forty (Nat.dvd_trans divides (by decide +kernel))
  have tab : (extension 740756237461).all (fun x => decide (¬ x ∣ 370378118731)) = true := by decide +kernel
  have fresh : d ∉ extension 740756237461 := fun inside =>
    (of_decide_eq_true (List.all_eq_true.mp tab _ inside)) divides
  have out := (List.mem_append.mp (part.mem_iff.mp mem)).resolve_left fresh
  have hf : 0 < exceptionalFloor := by decide +kernel
  have pos (t : Nat) (ht : t ∈ V) : 0 < t := Nat.lt_trans Nat.zero_lt_one (h.ordinary t ht).1.1
  have lo := Support26407PackingFloor.outside_gt_floor
    (Nat.lt_of_lt_of_le hf h.binaryFloor) (Nat.lt_of_lt_of_le hf h.otherFloor)
    V (extension 740756237461) _ pos part out h.balance
  change cutoff 740756237461 < d at lo
  have floor : cutoff 740756237461 = 288227261773 := by decide +kernel
  rw [floor] at lo
  have eq : d = 370378118731 := by
    obtain ⟨k,eq⟩ := divides
    cases k with
    | zero => simp at eq
    | succ k =>
      cases k with
      | zero => simpa using eq.symm
      | succ k =>
        have twice : 2 * d ≤ 370378118731 := calc
          2 * d ≤ k.succ.succ * d := Nat.mul_le_mul_right d (by omega)
          _ = 370378118731 := by simpa [Nat.mul_comm] using eq.symm
        omega
  exact eq ▸ mem

/-- The two candidate suppliers of 2258403163 cannot coexist when the indirect
supplier 740756237461 makes 370378118731 present. -/
theorem exclude289075604863 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (r : 225618225631 ∈ V)
    (p : 740756237461 ∈ V) : 289075604863 ∉ V := by
  intro q
  have m := force370378118731 h known r p
  have base : 2258403163 ∈ V := known (by decide +kernel)
  have eq := h.unique 2258403163 base 289075604863 q 370378118731 m
    (by decide +kernel) (by decide +kernel)
  exact (by decide : 289075604863 ≠ 370378118731) eq

/-- The indirect supplier produces a 38-member named core and leaves at least
one further ordinary prime above 1299476048525. -/
theorem support {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (r : 225618225631 ∈ V)
    (p : 740756237461 ∈ V) :
    39 ≤ V.length ∧ ∃ q ∈ V, q ∉ extension 740756237461 ++ [370378118731] ∧
      PrimeDivisors q ∧ 1299476048525 < q := by
  let K := extension 740756237461 ++ [370378118731]
  have b := Support26407BCDEBeyond925RForcing.force451236451261 h known r
  have m := force370378118731 h known r p
  have sub : K ⊆ V := add_known (add_known (add_known (add_known known r) b) p) m
  have kn : K.Nodup := by decide +kernel
  have part := split V K kn sub
  have pos (t : Nat) (ht : t ∈ V) : 0 < t := Nat.lt_trans Nat.zero_lt_one (h.ordinary t ht).1.1
  have ne : remainder V K ≠ [] := by
    intro em
    have eq := part
    rw [em] at eq
    exact Support26407PackingMass.exclude (U := 0) (D := 1) h.binaryFloor h.otherFloor
      V K [] pos eq (by decide) (fun _ => 0) (by simp) (by decide +kernel) (by decide +kernel) h.balance
  have size : K.length = 38 := by decide +kernel
  have len := part.length_eq
  rw [List.length_append, size] at len
  have nn := List.length_pos_iff.mpr ne
  refine ⟨by omega, ?_⟩
  obtain ⟨q,qs,hh⟩ := List.exists_cons_of_ne_nil ne
  have out : q ∈ remainder V K := by rw [hh]; exact List.mem_cons_self
  have laws := Support26407FactorSupport.laws_of_seed h.distinct kn sub h.child h.unique h.seedExclusive h.binaryCongruence
  have mem := Support26407FactorSupport.outside_mem laws out
  have fresh := Support26407FactorSupport.out_not_core laws out
  have hf : 0 < exceptionalFloor := by decide +kernel
  have lo := Support26407PackingFloor.outside_gt_floor (Nat.lt_of_lt_of_le hf h.binaryFloor)
    (Nat.lt_of_lt_of_le hf h.otherFloor) V K _ pos part out h.balance
  have cf : eulerNum K / (2 * K.prod - eulerNum K) = 1299476048525 := by decide +kernel
  rw [cf] at lo
  exact ⟨q,mem,fresh,(h.ordinary q mem).1,lo⟩

#print axioms force370378118731
#print axioms exclude289075604863
#print axioms support
end Support26407BCDEBeyond925R740
