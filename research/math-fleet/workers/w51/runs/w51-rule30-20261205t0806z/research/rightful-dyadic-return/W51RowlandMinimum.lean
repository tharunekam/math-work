module

public import W51RightfulRate

@[expose] public section
namespace W51.RowlandMinimum
open W51.RightfulReturn (evolve R)

def Diff (n j : Nat) : Prop :=
  ∃ q : Nat → Bool, R q j (2^n)≠R q j 0

private theorem singleton_outside (t j : Nat) (far : 2*t<j) :
    evolve (fun _ => false) t j=false := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => rfl
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero => omega
      | succ j =>
        rw [evolve,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)] <;> rfl

private theorem singleton_edge (t : Nat) : evolve (fun _ => false) t (2*t)=true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2*(t+1)=2*t+2 by omega,evolve,
      singleton_outside t (2*t+2) (by omega),singleton_outside t (2*t+1) (by omega),ih] <;> rfl

private theorem exists_diff (n : Nat) : ∃ j, Diff n j := by
  refine ⟨2*(2^n),fun _ => false,?_⟩
  have pos : 0<2^n := Nat.two_pow_pos _
  have black := singleton_edge (2^n)
  have white := singleton_outside 0 (2*2^n) (by omega)
  change evolve _ _ _≠evolve _ _ _
  rw [black,white]
  decide

private theorem least {P : Nat → Prop} (witness : ∃ j, P j) :
    ∃ a, P a ∧ ∀ i, P i → a≤i := by
  classical
  obtain ⟨j,hj⟩ := witness
  have search (b : Nat) : (∃ i, i≤b ∧ P i) → ∃ a, P a ∧ ∀ i, P i → a≤i := by
    induction b with
    | zero =>
      intro witness
      obtain ⟨i,hi,good⟩ := witness
      have eq : i=0 := by omega
      subst i
      exact ⟨0,good,fun i _ => Nat.zero_le i⟩
    | succ b ih =>
      intro h
      by_cases earlier : ∃ i, i≤b ∧ P i
      · exact ih earlier
      · obtain ⟨i,hi,good⟩ := h
        refine ⟨i,good,?_⟩
        intro j hj
        by_contra wrong
        exact earlier ⟨j,by omega,hj⟩
  exact search j ⟨j,Nat.le_refl j,hj⟩

/-- Minimum of the first differing zero-based coordinate over every interior
Boolean sequence. Constant white exterior and a first black site are built
into the edge normalization. The singleton guarantees a finite witness. -/
noncomputable def minimum (n : Nat) : Nat := Classical.choose (least (exists_diff n))

theorem specification (n : Nat) :
    Diff n (minimum n) ∧ ∀ j, Diff n j → minimum n≤j :=
  Classical.choose_spec (least (exists_diff n))

theorem realized (n : Nat) : ∃ q : Nat → Bool,
    R q (minimum n) (2^n)≠R q (minimum n) 0 ∧
    ∀ j, j<minimum n → R q j (2^n)=R q j 0 := by
  obtain ⟨found,low⟩ := specification n
  obtain ⟨q,bad⟩ := found
  refine ⟨q,bad,?_⟩
  intro j hj
  by_contra differ
  have impossible := low j ⟨q,differ⟩
  omega

/-- The minimum is taken over precisely the normalized full-line Rule 30
initial rows from the physical problem. -/
theorem diff_iff_physical (n j : Nat) : Diff n j ↔
    ∃ S : Nat → Int → Bool, W51.RightfulSpacetime.Evolves S ∧
      (∀ i, 0<i → S 0 i=false) ∧ S 0 0=true ∧
      S (2^n) ((↑(2^n : Nat) : Int)-j)≠S 0 ((0 : Int)-j) := by
  constructor
  · intro witness
    obtain ⟨q,h⟩ := witness
    refine ⟨W51.RightfulSpacetime.full q,W51.RightfulSpacetime.full_evolves q,
      W51.RightfulSpacetime.full_white q,W51.RightfulSpacetime.full_black q,?_⟩
    change evolve q (2^n) j≠evolve q 0 j at h
    rw [W51.RightfulSpacetime.full_realizes,W51.RightfulSpacetime.full_realizes] at h
    exact h
  · intro witness
    obtain ⟨S,step,white,black,h⟩ := witness
    refine ⟨fun k => S 0 (-(↑(k+1) : Int)),?_⟩
    change evolve _ (2^n) j≠evolve _ 0 j
    rw [W51.RightfulSpacetime.represented step white black,
      W51.RightfulSpacetime.represented step white black]
    exact h

theorem adaptive_lower (s n : Nat) (pos : 1≤n) (bounded : n≤W51.RightfulRate.capacity s) :
    2*n+1-s≤minimum n := by
  obtain ⟨q,bad⟩ := (specification n).1
  by_contra wrong
  have same := W51.RightfulRate.adaptive q s n pos bounded (minimum n) (by omega) 0
  exact bad (by simpa only [Nat.zero_add] using same)

#print axioms specification
#print axioms realized
#print axioms diff_iff_physical
#print axioms adaptive_lower
end W51.RowlandMinimum
