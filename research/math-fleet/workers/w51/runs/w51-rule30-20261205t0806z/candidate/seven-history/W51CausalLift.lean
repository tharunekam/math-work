import W51SevenHistory

/-! Lifting a center history by one tick at a fixed spatial column.
Two diagonal children require distinct earlier occurrences whose first
two eastern cells are both white. -/

namespace W51.CausalLift
open W51.SevenHistory

def Prefix (s : Nat → Int → Bool) (c : Int) (n : Nat) (w : Nat → Bool) (A : Nat) : Prop :=
  ∀ j, j<n → s (A+j) c=w j

def Child (s : Nat → Int → Bool) (c : Int) (n : Nat) (w : Nat → Bool)
    (T : Nat) (b z : Bool) : Prop :=
  ∃ A, A+n+1≤T ∧ Prefix s c n w A ∧ s (A+n) c=b ∧ s (A+n+1) (c+1)=z

theorem same_color (s : Nat → Int → Bool) (update : Evolves s) (t : Nat) (c : Int) :
    s (t+1) (c+1)=s t c ↔ s t (c+1)=false ∧ s t (c+2)=false := by
  rw [update t (c+1),show c+1-1=c by omega,show c+1+1=c+2 by omega]
  cases s t c <;> cases s t (c+1) <;> cases s t (c+2) <;> decide

/-- Exact relation between an extended physical observation and the preceding
eastern pair, valid for every Rule 30 trajectory. -/
theorem projection (s : Nat → Int → Bool) (update : Evolves s) (c : Int) (n : Nat) (w : Nat → Bool)
    (T : Nat) (b z : Bool) : Child s c n w T b z ↔
    ∃ A, A+n+1≤T ∧ Prefix s c n w A ∧ s (A+n) c=b ∧
      (s (A+n) (c+1) || s (A+n) (c+2))=xor b z := by
  have eq_ (A : Nat) (h : s (A+n) c=b) : s (A+n+1) (c+1)=z ↔
      (s (A+n) (c+1) || s (A+n) (c+2))=xor b z := by
    rw [update (A+n) (c+1),show c+1-1=c by omega,show c+1+1=c+2 by omega,h]
    cases b <;> cases z <;> cases s (A+n) (c+1) <;> cases s (A+n) (c+2) <;> decide
  constructor
  · rintro ⟨A,lim,word,wall,east⟩
    exact ⟨A,lim,word,wall,(eq_ A wall).mp east⟩
  · rintro ⟨A,lim,word,wall,east⟩
    exact ⟨A,lim,word,wall,(eq_ A wall).mpr east⟩

/-- A diagonal child has exactly the indicated labeling at a two-white
eastern pair; the last center value selects which child it produces. -/
theorem diagonal (s : Nat → Int → Bool) (update : Evolves s) (c : Int) (n : Nat) (w : Nat → Bool)
    (T : Nat) (b : Bool) : Child s c n w T b b ↔
    ∃ A, A+n+1≤T ∧ Prefix s c n w A ∧ s (A+n) c=b ∧
      s (A+n) (c+1)=false ∧ s (A+n) (c+2)=false := by
  constructor
  · rintro ⟨A,lim,word,wall,east⟩
    exact ⟨A,lim,word,wall,(same_color s update (A+n) c).mp (east.trans wall.symm)⟩
  · rintro ⟨A,lim,word,wall,pair⟩
    exact ⟨A,lim,word,wall,((same_color s update (A+n) c).mpr pair).trans wall⟩

/-- If the parent with a white first eastern cell is absent before F, both
diagonal children at this fixed column require inclusive deadline at least F+2. -/
theorem two_tick_delay (s : Nat → Int → Bool) (update : Evolves s) (c : Int)
    (n : Nat) (w : Nat → Bool) (F T : Nat)
    (rare : ∀ A, Prefix s c n w A → s (A+n) (c+1)=false → F≤A+n)
    (zero : Child s c n w T false false) (one : Child s c n w T true true) : F+2≤T := by
  obtain ⟨A,ha,wa,blackA,ea,_⟩ := (diagonal s update c n w T false).mp zero
  obtain ⟨B,hb,wb,blackB,eb,_⟩ := (diagonal s update c n w T true).mp one
  have left := rare A wa ea
  have right := rare B wb eb
  have diff : A≠B := by
    intro eq_
    rw [eq_,blackB] at blackA
    contradiction
  omega

#print axioms Prefix
#print axioms Child
#print axioms same_color
#print axioms projection
#print axioms diagonal
#print axioms two_tick_delay
end W51.CausalLift
