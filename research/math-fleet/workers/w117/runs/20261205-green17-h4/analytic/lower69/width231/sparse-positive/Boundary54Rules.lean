import Init

/-! Original progression semantics on 232 cells with the 54 specified blue positions. -/
namespace Green17Boundary54

def positions : List Nat := [2,4,6,8,10,12,14,16,18,20,22,24,26,28,32,34,36,42,44,48,50,56,58,60,62,66,68,70,72,76,78,82,88,90,92,94,96,98,100,102,104,106,110,112,114,116,122,124,126,128,130,132,134,136]

structure Model (f : Nat → Bool) : Prop where
  free : ∀ a d : Nat, 0<d → a+2*d<232 → f a=true → f (a+d)=true → f (a+2*d)=true → False
  hit : ∀ a d : Nat, 0<d → a+16*d<232 → ∃ k : Nat, k<17 ∧ f (a+k*d)=true
  fixed : ∀ i ∈ positions, f i=false

theorem forceTrue (b : Bool) (h : b=false → False) : b=true := by cases b <;> simp_all
theorem forceFalse (b : Bool) (h : b=true → False) : b=false := by cases b <;> simp_all

theorem no_blue (f : Nat → Bool) (m : Model f) (a d : Nat) (pos : 0<d) (fit : a+16*d<232)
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

theorem fixedFalse {f : Nat → Bool} (m : Model f) (i : Nat) (mem : i∈positions) (red : f i=true) : False := by
  rw [m.fixed i mem] at red
  contradiction

#print axioms fixedFalse
end Green17Boundary54
