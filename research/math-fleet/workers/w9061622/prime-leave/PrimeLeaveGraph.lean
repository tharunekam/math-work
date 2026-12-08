module

public import PrimeShiftDescent

@[expose] public section

namespace Erdos552.PrimeOrder

open scoped BigOperators
open Matrix

variable {p : ℕ} [prime : Fact p.Prime]

def noCommon (G : ZMod p→ZMod p→Bool) (u v : ZMod p) : Prop :=
  ¬∃ z,G u z=true ∧ G v z=true

def adjacencyMod (G : ZMod p→ZMod p→Bool) : Matrix (ZMod p) (ZMod p) (ZMod p) :=
  fun i j => (G i j).toNat

/-- At odd prime order, no cyclic labelling of the actual zero-codegree leave
is possible for a regular C4-free graph of degree at least three. -/
theorem prime_leave_cyclic_degree {G : ZMod p→ZMod p→Bool} (odd : p≠2) (k : ℕ) (small : k<p)
    (loopless : ∀ i,G i i=false) (symmetry : ∀ i j,G i j=G j i)
    (regular : ∀ i,∑ j : ZMod p,(G i j).toNat=k)
    (squareFree : ∀ {u v x y},u≠v→G u x=true→G v x=true→G u y=true→G v y=true→x=y)
    (cyclic : ∀ i j t : ZMod p,i≠j→(noCommon G (i+t) (j+t) ↔ noCommon G i j)) : k≤2 := by
  classical
  by_contra bad
  let A := adjacencyMod G
  have deg (i : ZMod p) : ∑ j,A i j=(k:ZMod p) := by
    change (∑ j,((G i j).toNat:ZMod p))=_
    rw [←Nat.cast_sum,regular]
  have asy (i j) : A i j=A j i := congrArg (fun b : Bool => (b.toNat:ZMod p)) (symmetry i j)
  have trA : A.trace=0 := by simp [Matrix.trace,A,adjacencyMod,loopless]
  have diagonal (i : ZMod p) : (A^2) i i=k := by
    rw [pow_two,Matrix.mul_apply,←deg i]
    apply Finset.sum_congr rfl
    intro j _
    rw [asy j i]
    change ((G i j).toNat:ZMod p)*(G i j).toNat=(G i j).toNat
    cases G i j <;> simp
  have off (i j : ZMod p) (diff : i≠j) : (A^2) i j=if noCommon G i j then 0 else 1 := by
    rw [pow_two,Matrix.mul_apply]
    by_cases no : noCommon G i j
    · rw [if_pos no]
      apply Finset.sum_eq_zero
      intro v _
      rw [asy v j]
      by_cases e : G i v=true
      · have f := Bool.eq_false_iff.mpr (fun f => no ⟨v,e,f⟩)
        simp [A,adjacencyMod,f]
      · simp [A,adjacencyMod,Bool.eq_false_iff.mpr e]
    · rw [if_neg no]
      obtain ⟨v,e,f⟩ := Classical.not_not.mp no
      rw [Finset.sum_eq_single v]
      · rw [asy v j]
        simp [A,adjacencyMod,e,f]
      · intro w _ ne
        rw [asy w j]
        by_cases a : G i w=true
        · have b := Bool.eq_false_iff.mpr (fun b => ne (squareFree diff a b e f))
          simp [A,adjacencyMod,b]
        · simp [A,adjacencyMod,Bool.eq_false_iff.mpr a]
      · simp
  have inv : ShiftInvariant (A^2) := by
    intro i j t
    by_cases eq : i=j
    · subst j; rw [diagonal,diagonal]
    · rw [off _ _ (by intro h; exact eq (add_right_cancel h)),off _ _ eq]
      simp only [cyclic i j t eq]
  have nz : (k:ZMod p)≠0 := by
    intro eq
    have divisor := (ZMod.natCast_eq_zero_iff k p).mp eq
    exact (Nat.not_le_of_gt small) (Nat.le_of_dvd (by omega) divisor)
  have inherited := prime_square_shift_descends A odd (k:ZMod p) nz trA asy deg inv
  have trans {i j : ZMod p} (e : G i j=true) (t : ZMod p) : G (i+t) (j+t)=true := by
    have h := inherited i j t
    change ((G (i+t) (j+t)).toNat:ZMod p)=(G i j).toNat at h
    cases out : G (i+t) (j+t)
    · simp [out,e] at h
    · rfl
  have occ : ∃ a,G 0 a=true := by
    by_contra! none
    have zero : (∑ v : ZMod p,(G 0 v).toNat)=0 := by simp [fun v => Bool.eq_false_iff.mpr (none v)]
    rw [regular] at zero
    omega
  obtain ⟨a,ha⟩ := occ
  have direction (b : ZMod p) (hb : G 0 b=true) : b=a ∨ b= -a := by
    by_cases eq : b=a
    · exact .inl eq
    · have active := trans hb a
      have second := trans ha b
      rw [zero_add,add_comm b a] at active
      rw [zero_add] at second
      have sum := squareFree (Ne.symm eq) active second ((symmetry a 0).trans ha) ((symmetry b 0).trans hb)
      right
      exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using sum)
  have limit (b : ZMod p) : (G 0 b).toNat≤(if b=a then 1 else 0)+(if b= -a then 1 else 0) := by
    cases ed : G 0 b with
    | false => simp
    | true =>
      rcases direction b ed with e|e <;> simp [e]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => limit b)
  rw [regular,Finset.sum_add_distrib] at total
  simp at total
  omega

#print axioms prime_leave_cyclic_degree

end Erdos552.PrimeOrder
