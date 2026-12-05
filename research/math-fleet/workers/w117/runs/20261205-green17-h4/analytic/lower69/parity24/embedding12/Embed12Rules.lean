import Init

/-! Original geometric clauses on 278 cells and explicit parity assignments. -/
namespace Green17Embed12

structure Coloring (f : Nat → Bool) : Prop where
  free : ∀ a d : Nat, 0<d → a+2*d<278 → f a=true → f (a+d)=true → f (a+2*d)=true → False
  hit : ∀ a d : Nat, 0<d → a+16*d<278 → ∃ j : Nat, j<17 ∧ f (a+j*d)=true

def Pinned (f : Nat → Bool) (points : List Nat) : Prop :=
  ∀ i : Nat, i<139 → f (2*i)=decide (i∈points)

theorem forceTrue (b : Bool) (h : b=false → False) : b=true := by cases b <;> simp_all
theorem forceFalse (b : Bool) (h : b=true → False) : b=false := by cases b <;> simp_all

theorem no_blue (f : Nat → Bool) (m : Coloring f) (a d : Nat) (pos : 0<d) (fit : a+16*d<278)
    (h0 : f (a+0*d)=false)
    (h1 : f (a+1*d)=false)
    (h2 : f (a+2*d)=false)
    (h3 : f (a+3*d)=false)
    (h4 : f (a+4*d)=false)
    (h5 : f (a+5*d)=false)
    (h6 : f (a+6*d)=false)
    (h7 : f (a+7*d)=false)
    (h8 : f (a+8*d)=false)
    (h9 : f (a+9*d)=false)
    (h10 : f (a+10*d)=false)
    (h11 : f (a+11*d)=false)
    (h12 : f (a+12*d)=false)
    (h13 : f (a+13*d)=false)
    (h14 : f (a+14*d)=false)
    (h15 : f (a+15*d)=false)
    (h16 : f (a+16*d)=false) : False := by
  obtain ⟨t,lt,red⟩ := m.hit a d pos fit
  have domain : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 := by omega
  rcases domain with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst t
  · rw [h0] at red
    contradiction
  · rw [h1] at red
    contradiction
  · rw [h2] at red
    contradiction
  · rw [h3] at red
    contradiction
  · rw [h4] at red
    contradiction
  · rw [h5] at red
    contradiction
  · rw [h6] at red
    contradiction
  · rw [h7] at red
    contradiction
  · rw [h8] at red
    contradiction
  · rw [h9] at red
    contradiction
  · rw [h10] at red
    contradiction
  · rw [h11] at red
    contradiction
  · rw [h12] at red
    contradiction
  · rw [h13] at red
    contradiction
  · rw [h14] at red
    contradiction
  · rw [h15] at red
    contradiction
  · rw [h16] at red
    contradiction

#print axioms no_blue


def reflect (f : Nat → Bool) (i : Nat) := f (277-i)

theorem reflect_model (f : Nat → Bool) (m : Coloring f) : Coloring (reflect f) where
  free a d pos fit x y z := by
    apply m.free (277-(a+2*d)) d pos (by omega) z
    · simpa only [reflect,show 277-(a+2*d)+d=277-(a+d) by omega] using y
    · simpa only [reflect,show 277-(a+2*d)+2*d=277-a by omega] using x
  hit a d pos fit := by
    obtain ⟨j,lt,red⟩ := m.hit (277-(a+16*d)) d pos (by omega)
    have bound := Nat.mul_le_mul_right d (show j≤16 by omega)
    have mul := Nat.sub_mul 16 j d
    exact ⟨16-j,by omega,by simpa only [reflect,show 277-(a+(16-j)*d)=277-(a+16*d)+j*d by omega] using red⟩


theorem mirror_pinned (f : Nat → Bool) (points : List Nat)
    (h : ∀ i : Nat, i<139 → f (2*i+1)=decide (138-i∈points)) : Pinned (reflect f) points := by
  intro i hi
  have p := h (138-i) (by omega)
  simpa only [reflect,show 2*(138-i)+1=277-2*i by omega,
    show 138-(138-i)=i by omega] using p

theorem both (points : List Nat) (no : ∀ f, Coloring f → Pinned f points → False)
    (f : Nat → Bool) (m : Coloring f) :
    (¬Pinned f points) ∧ (¬∀ i : Nat, i<139 → f (2*i+1)=decide (138-i∈points)) :=
  ⟨no f m,fun h => no (reflect f) (reflect_model f m) (mirror_pinned f points h)⟩

#print axioms both
end Green17Embed12
