module
prelude
public import PowerZeroShape
public import PowerTermWalk

@[expose] public section
namespace Erdos41.PowerSlots
open PowerTermWalk ThreeHalvesZero ShortPowerWalk

/-- Residual index lists in a proposed collision, after removal of all
common indices. Each floor value is at least two. -/
structure Candidate (D : Nat) (xs ys : List Nat) : Prop where
  boundedL : ∀ e∈xs, e≤D
  boundedR : ∀ e∈ys, e≤D
  largeL : ∀ e∈xs, 2≤floorValue e
  largeR : ∀ e∈ys, 2≤floorValue e
  disjoint : ∀ e∈xs, e∉ys
  budget : xs.length≤3
  length : xs.length=ys.length
  rounded : (xs.map floorValue).sum=(ys.map floorValue).sum

def side (D : Nat) (b : Bool) (ts : List Slot) : List Nat :=
  (ts.filter (fun t => t.plus==b)).map (fun t => D-t.gap)

theorem side_append (D : Nat) (b : Bool) (xs ys : List Slot) :
    side D b (xs++ys)=side D b xs++side D b ys := by simp [side]

def state (D : Nat) (xs ys : List Nat) : Int :=
  ((xs.map (w D)).sum:Int)-((ys.map (w D)).sum:Int)

private theorem state_nonzero (D : Nat) (xs ys a b : List Nat) (ne : xs++ys≠[])
    (c : Candidate D (xs++a) (ys++b)) : state D xs ys≠0 := by
  have h := PowerZeroShape.no_zero D xs ys a b ne (by
    intro e he
    rcases List.mem_append.mp he with l|r
    · exact c.boundedL e (List.mem_append_left _ l)
    · exact c.boundedR e (List.mem_append_left _ r))
    (fun e he hy => c.disjoint e (List.mem_append_left _ he) (List.mem_append_left _ hy))
    c.budget c.length (by
      intro e he
      rcases List.mem_append.mp he with l|r
      · exact c.largeL e (List.mem_append_right _ l)
      · exact c.largeR e (List.mem_append_right _ r)) c.rounded
  unfold state
  omega

private theorem mass_weight (D e : Nat) (eD : e≤D) : mass D e=w D (D-e) := by
  simp only [mass,w,show D-(D-e)=e by omega,Nat.mul_comm]

private theorem state_step (D : Nat) (xs ys : List Nat) (t : Slot) (top : t.gap≤D) :
    state D xs ys+termValue D t = state D (xs++side D true [t]) (ys++side D false [t]) := by
  cases b : t.plus <;> simp [state,termValue,b,side,mass_weight D t.gap top] <;> omega

private theorem split (D : Nat) (b : Bool) (xs : List Nat) (t : Slot) (ts : List Slot) :
    (xs++side D b [t])++side D b ts=xs++side D b (t::ts) := by
  simpa only [List.singleton_append] using
    (show (xs++side D b [t])++side D b ts=xs++side D b ([t]++ts) by
      rw [side_append,List.append_assoc])

theorem no_zero_prefix (D : Nat) (ts : List Slot) (xs ys : List Nat)
    (top : ∀ t∈ts, t.gap≤D) (somePos : xs≠[])
    (c : Candidate D (xs++side D true ts) (ys++side D false ts)) :
    Avoid D (state D xs ys) ts := by
  induction ts generalizing xs ys with
  | nil => trivial
  | cons t ts ih =>
    let xp := xs++side D true [t]
    let yp := ys++side D false [t]
    have next : Candidate D (xp++side D true ts) (yp++side D false ts) := by
      simpa only [xp,yp,split] using c
    have nx : xp≠[] := by simp [xp,somePos]
    have value := state_step D xs ys t (top t (by simp))
    change state D xs ys+termValue D t≠0 ∧ Avoid D (state D xs ys+termValue D t) ts
    rw [value]
    exact ⟨state_nonzero D xp yp _ _ (by simp [nx]) next,
      ih xp yp (fun r hr => top r (List.mem_cons_of_mem t hr)) nx next⟩

theorem finish (D : Nat) (ts : List Slot) (xs ys : List Nat)
    (top : ∀ t∈ts, t.gap≤D) :
    state D xs ys+(ts.map (termValue D)).sum =
      state D (xs++side D true ts) (ys++side D false ts) := by
  induction ts generalizing xs ys with
  | nil => simp [side]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,←Int.add_assoc]
    rw [state_step D xs ys t (top t (by simp)),
      ih _ _ (fun a ha => top a (List.mem_cons_of_mem t ha)),split,split]

end Erdos41.PowerSlots
#print axioms Erdos41.PowerSlots.no_zero_prefix
#print axioms Erdos41.PowerSlots.finish
