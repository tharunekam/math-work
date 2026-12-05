module
prelude
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.RCases
public import Init.Omega

@[expose] public section
namespace Erdos41.FrontierBitProjection

abbrev Stage := Nat × Nat

/-- A stage moves some set bits leftwards in the bit numbering and
selects the output positions belonging to its mask. -/
def step (s : Stage) (x : Nat) := (x ||| (x >>> s.1)) &&& s.2

/-- Pull a target set of output positions back across a stage. -/
def back (s : Stage) (r : Nat) := (r &&& s.2) ||| ((r &&& s.2) <<< s.1)

def project : List Stage → Nat → Nat
  | [],x => x
  | s::ss,x => project ss (step s x)

def preimage : List Stage → Nat → Nat
  | [],r => r
  | s::ss,r => back s (preimage ss r)

def intersects (x r : Nat) := ∃i,x.testBit i=true ∧ r.testBit i=true

private theorem or_cases {a b : Bool} (h : (a||b)=true) : a=true ∨ b=true := by
  cases a <;> cases b <;> simp_all

theorem step_sound (s : Stage) (x r : Nat) (hit : intersects (step s x) r) : intersects x (back s r) := by
  obtain ⟨i,mark,goal⟩ := hit
  rw [step,Nat.testBit_and,Nat.testBit_or] at mark
  obtain ⟨yes,mask⟩ := Bool.and_eq_true_iff.mp mark
  have both : (r &&& s.2).testBit i=true := by simp only [Nat.testBit_and,goal,mask,Bool.true_and]
  rcases or_cases yes with a | b
  · exact ⟨i,a,by simp only [back,Nat.testBit_or,both,Bool.true_or]⟩
  · rw [Nat.testBit_shiftRight] at b
    have one : ((r &&& s.2) <<< s.1).testBit (s.1+i)=true := by
      rw [Nat.testBit_shiftLeft]
      apply Bool.and_eq_true_iff.mpr
      exact ⟨decide_eq_true (by omega),by rw [show s.1+i-s.1=i by omega]; exact both⟩
    exact ⟨s.1+i,b,by simp only [back,Nat.testBit_or,one,Bool.or_true]⟩

theorem project_sound (ss : List Stage) (x r : Nat) (hit : intersects (project ss x) r) :
    intersects x (preimage ss r) := by
  induction ss generalizing x with
  | nil => exact hit
  | cons s ss ih => exact step_sound s x (preimage ss r) (ih (step s x) hit)

theorem singleton (i j : Nat) : (1 <<< i).testBit j=true ↔ i=j := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨le,val⟩
    have ge := of_decide_eq_true le
    have z := Nat.testBit_one_eq_true_iff_self_eq_zero.mp val
    omega
  · rintro rfl
    exact ⟨decide_eq_true (Nat.le_refl _),Nat.testBit_one_eq_true_iff_self_eq_zero.mpr (by omega)⟩

/-- A precomputed one-bit trace certifies an output for every possible
input bitset without running the bit network separately per input bit. -/
theorem route (ss : List Stage) (x j i : Nat) (cert : preimage ss (1 <<< j)=1 <<< i)
    (set_ : (project ss x).testBit j=true) : x.testBit i=true := by
  have before := project_sound ss x (1 <<< j) ⟨j,set_,(singleton j j).mpr rfl⟩
  rw [cert] at before
  obtain ⟨k,hx,bit⟩ := before
  have eq := (singleton i k).mp bit
  rwa [eq]

end Erdos41.FrontierBitProjection
#print axioms Erdos41.FrontierBitProjection.step_sound
#print axioms Erdos41.FrontierBitProjection.project_sound
#print axioms Erdos41.FrontierBitProjection.route
