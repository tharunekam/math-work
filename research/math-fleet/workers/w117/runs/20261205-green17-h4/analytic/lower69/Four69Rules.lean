import HalfDisjunction

/-! Direct original progression rules for checking the incompatibility of the sparse parity windows. -/
namespace Green17Four69
open Green17Tight139

def Pattern (f : Nat → Bool) (s t : Nat) : Prop :=
  ∀ i : Nat, i<69 → (f (s+i*2)=true ↔ i=t ∨ i=t+17 ∨ i=t+22 ∨ i=t+39)

theorem blueAt {f : Nat → Bool} {s t : Nat} (p : Pattern f s t) (i : Nat) (fit : i<69)
    (miss : ¬(i=t ∨ i=t+17 ∨ i=t+22 ∨ i=t+39)) : f (s+i*2)=false := by
  cases b : f (s+i*2)
  · rfl
  · exact False.elim (miss ((p i fit).mp b))

theorem forceTrue (b : Bool) (h : b=false → False) : b=true := by cases b <;> simp_all
theorem forceFalse (b : Bool) (h : b=true → False) : b=false := by cases b <;> simp_all

theorem no_blue (f : Nat → Bool) (m : Original278 f) (a d : Nat) (pos : 0<d) (fit : a+16*d<278)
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
end Green17Four69
