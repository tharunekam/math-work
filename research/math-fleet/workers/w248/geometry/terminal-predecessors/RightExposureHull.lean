import RightExposure

namespace MO515077.RightExposure

/-- Reach the physical top set in at most n marked right steps, starting at x. -/
inductive Reaches : Nat → Mat → Prop
  | here {n x} (h : x ∈ top) : Reaches n x
  | step {n x y} (hy : y ∈ neighbors x) (h : Reaches n y) : Reaches (n+1) x

def near : Nat → Mat → Bool
  | 0,x => decide (x ∈ top)
  | n+1,x => decide (x ∈ top) || (neighbors x).any (near n)

theorem near_iff (n : Nat) (x : Mat) : near n x = true ↔ Reaches n x := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h
      exact .here (of_decide_eq_true h)
    · intro h
      cases h with
      | here h => exact decide_eq_true h
  | succ n ih =>
    simp only [near, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro (h | ⟨y,hy,h⟩)
      · exact .here h
      · exact .step hy ((ih y).1 h)
    · intro h
      cases h with
      | here h => exact Or.inl h
      | step hy h => exact Or.inr ⟨_,hy,(ih _).2 h⟩

def exactAt (n : Nat) (x : Mat) : Prop :=
  Reaches n x ∧ ∀ k, k<n → ¬Reaches k x

theorem reaches_succ {n : Nat} {x : Mat} (h : Reaches n x) : Reaches (n+1) x := by
  induction h with
  | here h => exact .here h
  | step hy h ih => exact .step hy ih

theorem reaches_mono {m n : Nat} {x : Mat} (hm : m≤n) (h : Reaches m x) : Reaches n x := by
  induction hm with
  | refl => exact h
  | step hle ih => exact reaches_succ ih

def exactTest (n : Nat) (x : Mat) : Bool :=
  near n x && (n==0 || !(near (n-1) x))

theorem exact_checked {n : Nat} {x : Mat} (h : exactTest n x = true) : exactAt n x := by
  simp only [exactTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  refine ⟨(near_iff n x).1 h.1,?_⟩
  intro k hk hr
  rcases h.2 with hzero | hno
  · omega
  · have hb := (near_iff (n-1) x).2 (reaches_mono (by omega) hr)
    simp_all

structure Witness where
  source : Mat
  height : Nat
  target : Mat
deriving DecidableEq, Repr

def hullCertificate : List Witness :=
  [⟨⟨1,0,0,1⟩,2,⟨1,1,0,1⟩⟩,
  ⟨⟨0,1,-1,0⟩,2,⟨0,1,-1,1⟩⟩,
  ⟨⟨0,1,-1,-1⟩,1,⟨0,1,-1,0⟩⟩,
  ⟨⟨1,0,-1,1⟩,0,⟨0,1,-1,-1⟩⟩,
  ⟨⟨1,1,-1,0⟩,0,⟨1,-1,0,1⟩⟩,
  ⟨⟨1,-1,0,1⟩,1,⟨1,0,0,1⟩⟩,
  ⟨⟨1,-1,-1,2⟩,0,⟨1,-2,-1,3⟩⟩,
  ⟨⟨1,1,-2,-1⟩,0,⟨1,2,-2,-3⟩⟩,
  ⟨⟨1,0,-2,1⟩,0,⟨1,-1,-2,3⟩⟩,
  ⟨⟨0,1,-1,-2⟩,0,⟨0,1,-1,-3⟩⟩,
  ⟨⟨1,2,-2,-3⟩,1,⟨2,-1,-3,2⟩⟩,
  ⟨⟨2,-1,-3,2⟩,2,⟨2,-3,-3,5⟩⟩,
  ⟨⟨2,1,-3,-1⟩,2,⟨2,3,-3,-4⟩⟩,
  ⟨⟨1,-2,-1,3⟩,1,⟨2,1,-3,-1⟩⟩,
  ⟨⟨0,1,-1,-3⟩,1,⟨1,0,-3,1⟩⟩,
  ⟨⟨1,0,-3,1⟩,2,⟨1,-1,-3,4⟩⟩,
  ⟨⟨1,1,-3,-2⟩,2,⟨1,2,-3,-5⟩⟩,
  ⟨⟨1,-1,-2,3⟩,1,⟨1,1,-3,-2⟩⟩,
  ⟨⟨1,-2,0,1⟩,0,⟨1,-1,0,1⟩⟩,
  ⟨⟨2,1,-1,0⟩,0,⟨2,3,-1,-1⟩⟩,
  ⟨⟨2,-1,-1,1⟩,0,⟨2,-3,-1,2⟩⟩,
  ⟨⟨1,2,-1,-1⟩,0,⟨1,3,-1,-2⟩⟩,
  ⟨⟨2,3,-1,-1⟩,1,⟨2,5,-1,-2⟩⟩,
  ⟨⟨3,-2,-1,1⟩,0,⟨2,3,-1,-1⟩⟩,
  ⟨⟨3,1,-1,0⟩,0,⟨3,4,-1,-1⟩⟩,
  ⟨⟨1,-3,0,1⟩,0,⟨1,-4,0,1⟩⟩,
  ⟨⟨3,-5,-1,2⟩,1,⟨5,3,-2,-1⟩⟩,
  ⟨⟨5,3,-2,-1⟩,2,⟨5,8,-2,-3⟩⟩,
  ⟨⟨5,-2,-2,1⟩,3,⟨5,-7,-2,3⟩⟩,
  ⟨⟨2,5,-1,-2⟩,2,⟨5,-2,-2,1⟩⟩,
  ⟨⟨1,-4,0,1⟩,1,⟨4,1,-1,0⟩⟩,
  ⟨⟨4,1,-1,0⟩,2,⟨4,5,-1,-1⟩⟩,
  ⟨⟨4,-3,-1,1⟩,2,⟨4,-7,-1,2⟩⟩,
  ⟨⟨3,4,-1,-1⟩,1,⟨4,-3,-1,1⟩⟩,
  ⟨⟨1,3,-1,-2⟩,1,⟨3,-1,-2,1⟩⟩,
  ⟨⟨3,-1,-2,1⟩,2,⟨3,-4,-2,3⟩⟩,
  ⟨⟨3,2,-2,-1⟩,2,⟨3,5,-2,-3⟩⟩,
  ⟨⟨2,-3,-1,2⟩,1,⟨3,2,-2,-1⟩⟩]

def checked (w : Witness) : Bool :=
  exactTest w.height w.source && exactTest (w.height+1) w.target &&
  decide (w.target ∈ neighbors w.source)

set_option maxRecDepth 100000 in
theorem all_hull_witnesses : ∀ w∈hullCertificate, checked w = true := by decide

theorem finite_hull_extends {x : Mat} (hx : x ∈ hullCertificate.map Witness.source) :
    ∃ n y, exactAt n x ∧ y ∈ neighbors x ∧ exactAt (n+1) y := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  have h := all_hull_witnesses w hw
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨w.height,w.target,exact_checked h.1.1,h.2,exact_checked h.1.2⟩

#print axioms near_iff
#print axioms all_hull_witnesses
#print axioms finite_hull_extends
end MO515077.RightExposure
