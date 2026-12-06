import W51WallPeriodicGap

/-! For a positive periodic driver, every legal boundary prefix extends
to a temporally periodic western trajectory obeying the black-time law
forever. Its initial row matches the unique prescribed western prefix.
The completion has a black cell in every block of twice its clock
length whenever the driver has a black phase. Thus a nonwhite driver
admits these completions near every surviving finite prefix, with a
quantitatively non-finite tail. -/
namespace W51.WallPeriodicCompletion

open W51.ForcedHalf W51.ForcedPrefixes W51.WallPeriodicGap

private theorem repeat_clock {w : Nat → Bool} {p : Nat} (per : Periodic p w) (n : Nat) :
    Periodic (n*p) w := by
  intro t
  induction n with
  | zero => simp
  | succ n ih => simpa only [Nat.succ_mul,←Nat.add_assoc,per] using ih

theorem plane_clock {w b : Nat → Bool} {P : Nat} (wall : Periodic P w)
    (boundary : Periodic P b) (j : Nat) : Periodic P (fun t => plane w b t j) := by
  have pair (k : Nat) : Periodic P (fun t => plane w b t k) ∧
      Periodic P (fun t => plane w b t (k+1)) := by
    induction k with
    | zero =>
      refine ⟨boundary,?_⟩
      intro t
      change xor (b (t+P+1)) (b (t+P) || w (t+P))=xor (b (t+1)) (b t || w t)
      rw [show t+P+1=t+1+P by omega,boundary (t+1),boundary t,wall t]
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      intro t
      change xor (plane w b (t+P+1) (k+1)) (plane w b (t+P) (k+1) || plane w b (t+P) k)=
        xor (plane w b (t+1) (k+1)) (plane w b t (k+1) || plane w b t k)
      rw [show t+P+1=t+1+P by omega,ih.2 (t+1),ih.2 t,ih.1 t]
  exact (pair j).1

/-- P can be any positive multiple of the wall period covering the prefix. -/
theorem complete {w X} (ex : Evolves w X) {p : Nat} (wall : Periodic p w)
    (K n : Nat) (pos : 0<n*p) (room : K≤n*p)
    (fit : ∀ i, i<K → w i=true → X i 0≠w (i+1)) :
    ∃ Y, Evolves w Y ∧ (∀ j, Periodic (n*p) (fun t => Y t j)) ∧
      (∀ t, w t=true → Y t 0≠w (t+1)) ∧ (∀ j, j<K → Y 0 j=X 0 j) ∧
      ((∃ t, w t=true) → ∀ T L, ∃ j, L≤j ∧ j<L+2*(n*p) ∧ Y T j=true) := by
  let P := n*p
  have wp : Periodic P w := repeat_clock wall n
  let b (t : Nat) := if t%P<K then X (t%P) 0 else !w (t%P+1)
  have bp : Periodic P b := by
    intro t
    simp only [b,Nat.add_mod_right]
  let Y := plane w b
  have ey : Evolves w Y := plane_evolves w b
  have py : ∀ j, Periodic P (fun t => Y t j) := plane_clock wp bp
  have equal (i : Nat) (hi : i<K) : Y i 0=X i 0 := by
    change (if i%P<K then X (i%P) 0 else !w (i%P+1))=_
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi room),if_pos hi]
  refine ⟨Y,ey,py,?_,?_,fun on => bounded_gaps ey P pos py on⟩
  · intro t on
    have r := reduce_phase pos wp t
    have shifted : Periodic P (fun t => w (t+1)) := fun t => by
      change w (t+P+1)=w (t+1)
      rw [show t+P+1=t+1+P by omega,wp]
    have next := reduce_phase pos shifted t
    change w (t+1)=w (t%P+1) at next
    change (if t%P<K then X (t%P) 0 else !w (t%P+1))≠w (t+1)
    rw [next]
    split
    · rename_i early
      exact fit _ early (r.symm.trans on)
    · cases w (t%P+1) <;> decide
  · intro j hj
    classical
    apply Classical.byContradiction
    intro diff
    obtain ⟨d,small,first⟩ := first_of_mismatch (Y 0) (X 0) j diff
    have ne := (first_observation ey ex d 0 first).2
    apply ne
    simpa only [Nat.zero_add] using equal d (by omega)

#print axioms plane_clock
#print axioms complete
end W51.WallPeriodicCompletion
