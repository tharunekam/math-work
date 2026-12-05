module
prelude
public import Init

@[expose] public section
namespace Erdos41.FiniteColumnCompactness

def Often (P : Nat → Prop) : Prop := ∀N,∃t,N≤t ∧ P t

theorem pigeon {P : Nat → Prop} (frequent : Often P) (f : Nat → Nat) (B : Nat)
    (bound : ∀t,f t≤B) : ∃v,Often (fun t => P t ∧ f t=v) := by
  apply Classical.byContradiction
  intro no
  have avoid (x : Nat) : ∃N,∀t,N≤t → P t → f t≠x := by
    have finite : ¬∀N,∃t,N≤t ∧ (P t ∧ f t=x) := fun yes => no ⟨x,yes⟩
    obtain ⟨N,stop⟩ := Classical.not_forall.mp finite
    exact ⟨N,fun t lt ht eq => stop ⟨t,lt,ht,eq⟩⟩
  have uniform (b : Nat) : ∃N,∀x,x≤b → ∀t,N≤t → P t → f t≠x := by
    induction b with
    | zero =>
      obtain ⟨N,hn⟩ := avoid 0
      refine ⟨N,fun x hx => ?_⟩
      obtain rfl : x=0 := by omega
      exact hn
    | succ b ih =>
      obtain ⟨M,old⟩ := ih
      obtain ⟨K,last⟩ := avoid (b+1)
      refine ⟨M+K,fun x hx t ht active => ?_⟩
      by_cases eq : x=b+1
      · subst x; exact last t (by omega) active
      · exact old x (by omega) t (by omega) active
  obtain ⟨N,dead⟩ := uniform B
  obtain ⟨t,late,ht⟩ := frequent N
  exact dead (f t) (bound t) t late ht rfl

structure Cohort where
  member : Nat → Prop
  frequent : Often member

noncomputable def value (g : Nat → Nat → Nat) (b : Nat → Nat) (bound : ∀t j,g t j≤b j)
    (j : Nat) (p : Cohort) : Nat :=
  Classical.choose (pigeon p.frequent (fun t => g t j) (b j) (fun t => bound t j))

noncomputable def child (g : Nat → Nat → Nat) (b : Nat → Nat) (bound : ∀t j,g t j≤b j)
    (j : Nat) (p : Cohort) : Cohort :=
  ⟨fun t => p.member t ∧ g t j=value g b bound j p,
   Classical.choose_spec (pigeon p.frequent (fun t => g t j) (b j) (fun t => bound t j))⟩

noncomputable def stage (g : Nat → Nat → Nat) (b : Nat → Nat) (bound : ∀t j,g t j≤b j) :
    Nat → Cohort
  | 0 => ⟨fun _ => True,fun N => ⟨N,Nat.le_refl _,trivial⟩⟩
  | j+1 => child g b bound j (stage g b bound j)

/-- A family with finite pointwise value bounds has a diagonal limit.
Every finite initial segment occurs as late in the family as desired. -/
theorem diagonal (g : Nat → Nat → Nat) (b : Nat → Nat) (bound : ∀t j,g t j≤b j) :
    ∃f : Nat → Nat,∀k N,∃t,N≤t ∧ ∀j,j<k → f j=g t j := by
  let p := stage g b bound
  let f := fun j => value g b bound j (p j)
  have agree (k t : Nat) (ht : (p k).member t) : ∀j,j<k → f j=g t j := by
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      change (p k).member t ∧ g t k=f k at ht
      intro j hj
      by_cases eq : j=k
      · subst j; exact ht.2.symm
      · exact ih ht.1 j (by omega)
  refine ⟨f,fun k N => ?_⟩
  obtain ⟨t,late,active⟩ := (p k).frequent N
  exact ⟨t,late,agree k t active⟩

end Erdos41.FiniteColumnCompactness
#print axioms Erdos41.FiniteColumnCompactness.diagonal
