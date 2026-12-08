module

public import Init

@[expose] public section

namespace Erdos552.ExteriorIncidence

def lambda (q p : Nat) := 4*p-(q*q+q+1)

/-- The sizes of the positive degree classes in the exterior incidence
graph of core edges. All possible weights here are at most six. -/
structure Counts (q p s : Nat) where
  n : Nat → Nat
  mass : n 1+2*n 2+3*n 3+4*n 4+5*n 5+6*n 6=8*p
  vertices : n 1+n 2+n 3+n 4+n 5+n 6≤s
  inactive : ∀ i, 0<i → (4*p/(q+1)<i ∨ lambda q p≤i) → n i=0
  paired : ∀ i, 0<i → i<lambda q p →
    i*n i=(lambda q p-i)*n (lambda q p-i)

def starClasses (n : Nat → Nat) : Prop :=
  n 1=12 ∧ n 2=0 ∧ n 3=0 ∧ n 4=3 ∧ n 5=0 ∧ n 6=0

def otherClasses (n : Nat → Nat) : Prop :=
  n 1=0 ∧ n 2=6 ∧ n 3=4 ∧ n 4=0 ∧ n 5=0 ∧ n 6=0

theorem two_quotient (p s : Nat) (c : Counts 2 p s)
    (lo : 2<p) (upper : p≤4) :
    p=3 ∧ (starClasses c.n ∨ otherClasses c.n) := by
  have possibilities : p=3 ∨ p=4 := by omega
  rcases possibilities with rfl | rfl
  · have mass := c.mass
    change c.n 1+2*c.n 2+3*c.n 3+4*c.n 4+5*c.n 5+6*c.n 6=24 at mass
    have z5 : c.n 5=0 := c.inactive 5 (by decide) (by unfold lambda; decide)
    have z6 : c.n 6=0 := c.inactive 6 (by decide) (by unfold lambda; decide)
    have h1 := c.paired 1 (by decide) (by unfold lambda; decide)
    change 1*c.n 1=4*c.n 4 at h1
    have h2 := c.paired 2 (by decide) (by unfold lambda; decide)
    change 2*c.n 2=3*c.n 3 at h2
    refine ⟨rfl,?_⟩
    unfold starClasses otherClasses
    omega
  · have mass := c.mass
    change c.n 1+2*c.n 2+3*c.n 3+4*c.n 4+5*c.n 5+6*c.n 6=32 at mass
    have z6 : c.n 6=0 := c.inactive 6 (by decide) (by unfold lambda; decide)
    have peer1 : c.n 8=0 := c.inactive 8 (by decide) (by unfold lambda; decide)
    have h1 := c.paired 1 (by decide) (by unfold lambda; decide)
    change 1*c.n 1=8*c.n 8 at h1
    rw [peer1] at h1
    have peer2 : c.n 7=0 := c.inactive 7 (by decide) (by unfold lambda; decide)
    have h2 := c.paired 2 (by decide) (by unfold lambda; decide)
    change 2*c.n 2=7*c.n 7 at h2
    rw [peer2] at h2
    have h3 := c.paired 3 (by decide) (by unfold lambda; decide)
    change 3*c.n 3=6*c.n 6 at h3
    have h4 := c.paired 4 (by decide) (by unfold lambda; decide)
    change 4*c.n 4=5*c.n 5 at h4
    omega

theorem four_quotient (p s : Nat) (c : Counts 4 p s)
    (positive : 21 < 4*p) (nonnegative : 5*(4*p-21)≤8*p) (size : p=6 → s≤33) : False := by
  have possibilities : p=6 ∨ p=7 ∨ p=8 := by omega
  rcases possibilities with rfl | rfl | rfl
  · have mass := c.mass
    change c.n 1+2*c.n 2+3*c.n 3+4*c.n 4+5*c.n 5+6*c.n 6=48 at mass
    have z3 : c.n 3=0 := c.inactive 3 (by decide) (by unfold lambda; decide)
    have z4 : c.n 4=0 := c.inactive 4 (by decide) (by unfold lambda; decide)
    have z5 : c.n 5=0 := c.inactive 5 (by decide) (by unfold lambda; decide)
    have z6 : c.n 6=0 := c.inactive 6 (by decide) (by unfold lambda; decide)
    have h1 := c.paired 1 (by decide) (by unfold lambda; decide)
    change 1*c.n 1=2*c.n 2 at h1
    have nodes := c.vertices
    have bound := size rfl
    omega
  · have mass := c.mass
    change c.n 1+2*c.n 2+3*c.n 3+4*c.n 4+5*c.n 5+6*c.n 6=56 at mass
    have z6 : c.n 6=0 := c.inactive 6 (by decide) (by unfold lambda; decide)
    have h1 := c.paired 1 (by decide) (by unfold lambda; decide)
    change 1*c.n 1=6*c.n 6 at h1
    have h2 := c.paired 2 (by decide) (by unfold lambda; decide)
    change 2*c.n 2=5*c.n 5 at h2
    have h3 := c.paired 3 (by decide) (by unfold lambda; decide)
    change 3*c.n 3=4*c.n 4 at h3
    omega
  · have mass := c.mass
    change c.n 1+2*c.n 2+3*c.n 3+4*c.n 4+5*c.n 5+6*c.n 6=64 at mass
    have peer1 : c.n 10=0 := c.inactive 10 (by decide) (by unfold lambda; decide)
    have h1 := c.paired 1 (by decide) (by unfold lambda; decide)
    change 1*c.n 1=10*c.n 10 at h1
    rw [peer1] at h1
    have peer2 : c.n 9=0 := c.inactive 9 (by decide) (by unfold lambda; decide)
    have h2 := c.paired 2 (by decide) (by unfold lambda; decide)
    change 2*c.n 2=9*c.n 9 at h2
    rw [peer2] at h2
    have peer3 : c.n 8=0 := c.inactive 8 (by decide) (by unfold lambda; decide)
    have h3 := c.paired 3 (by decide) (by unfold lambda; decide)
    change 3*c.n 3=8*c.n 8 at h3
    rw [peer3] at h3
    have peer4 : c.n 7=0 := c.inactive 7 (by decide) (by unfold lambda; decide)
    have h4 := c.paired 4 (by decide) (by unfold lambda; decide)
    change 4*c.n 4=7*c.n 7 at h4
    rw [peer4] at h4
    have h5 := c.paired 5 (by decide) (by unfold lambda; decide)
    change 5*c.n 5=6*c.n 6 at h5
    omega

/-- A positive even quotient degree at most four forces the triangle
quotient and exactly one of two exterior weight histograms. -/
theorem classify_low_counts (q p s : Nat) (degrees : q=2 ∨ q=4)
    (lo : q<p) (upper : p≤q*(q+1)/2+1) (size : s≤6*q+9)
    (positive : q*q+q+1 < 4*p) (nonnegative : (q+1)*lambda q p≤8*p)
    (c : Counts q p s) :
    q=2 ∧ p=3 ∧ (starClasses c.n ∨ otherClasses c.n) := by
  rcases degrees with rfl | rfl
  · exact ⟨rfl,two_quotient p s c lo upper⟩
  · exact False.elim (four_quotient p s c positive nonnegative (fun _ => size))

end Erdos552.ExteriorIncidence

#print axioms Erdos552.ExteriorIncidence.classify_low_counts
