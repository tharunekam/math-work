module
public import Init
public section

universe u

namespace Erdos132.ProjectionSweep

/-- Ranks are relative to the middle cut between -1 and 0. A radius d
specifies the 2d central positions. -/
def Centered {α : Type u} (order : Int → α) (onLine : α → Prop) (d : Int) : Prop :=
  ∀ i : Int, -d≤i → i<d → onLine (order i)

/-- If a move can dislodge a position only by tying it with a neighbor,
three consecutive points of an earlier event line protect their middle
position. Distinct event directions cannot tie a pair on that line. -/
theorem fixed_interior {α : Type u} {before after : Int → α} {tie : α → α → Prop}
    {onLine : α → Prop}
    (moves : ∀ i, before i≠after i → tie (before (i-1)) (before i) ∨ tie (before i) (before (i+1)))
    (distinct : ∀ i, before i ≠ before (i+1))
    (transverse : ∀ x y, onLine x → onLine y → x≠y → ¬tie x y)
    (i : Int) (left : onLine (before (i-1))) (middle : onLine (before i))
    (right : onLine (before (i+1))) : before i=after i := by
  apply Classical.byContradiction
  intro ne
  rcases moves i ne with h|h
  · have adj : before (i-1)≠before i := by
      have arith : i-1+1=i := by omega
      simpa only [arith] using distinct (i-1)
    exact transverse _ _ left middle adj h
  · exact transverse _ _ middle right (distinct i) h

/-- One nonparallel event erodes at most one position at each end of a
centered block whose points all lie on a chosen line. -/
theorem erode_one {α : Type u} {before after : Int → α} {onLine : α → Prop} {d : Int}
    (stable : ∀ i, onLine (before (i-1)) → onLine (before i) →
      onLine (before (i+1)) → before i=after i)
    (block : Centered before onLine (d+1)) : Centered after onLine d := by
  intro i lo hi
  have prev := block (i-1) (by omega) (by omega)
  have here := block i (by omega) (by omega)
  have next := block (i+1) (by omega) (by omega)
  exact stable i prev here next ▸ here

/-- Through k consecutive moves, the original central line block persists
after dropping at most k positions at each end. -/
theorem erode {α : Type u} (order : Nat → Int → α) (onLine : α → Prop)
    (depth : Int) (depthAtZero : Centered (order 0) onLine depth)
    (stable : ∀ t i, onLine (order t (i-1)) → onLine (order t i) →
      onLine (order t (i+1)) → order t i=order (t+1) i) (k : Nat) :
    Centered (order k) onLine (depth-(k:Int)) := by
  induction k with
  | zero => simpa using depthAtZero
  | succ k ih =>
    have arithmetic : depth-(k:Int)=(depth-(k+1:Nat))+1 := by omega
    rw [arithmetic] at ih
    exact erode_one (stable k) ih

/-- For successive crossing events at a<b, the forward-protected middle
pair of the first line and backward-protected middle pair of the second
line cannot occupy the same chamber. The cyclic gap is at least the sum
of their depths. Windows can be restricted to the chambers of this gap. -/
theorem crossing_gap {α : Type u} (order : Int → Int → α) (L M : α → Prop)
    (a b u v : Int) (seq : a<b) (up : 0<u) (vp : 0<v)
    (pair : ∀ t, a≤t → t<b → order t (-1)≠order t 0)
    (unique : ∀ x y, L x → L y → M x → M y → x=y)
    (left : ∀ t, a≤t → t<b → t<a+u → Centered (order t) L 1)
    (right : ∀ t, a≤t → t<b → b-v≤t → Centered (order t) M 1) :
    u+v≤b-a := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,af,bf,lt₁,lt₂⟩ : ∃ t : Int, a≤t ∧ b-v≤t ∧ t<b ∧ t<a+u := by
    by_cases ord : a≤b-v
    · exact ⟨b-v,ord,by omega,by omega,by omega⟩
    · exact ⟨a,by omega,by omega,seq,by omega⟩
  have hL := left t af lt₁ lt₂
  have hM := right t af lt₁ bf
  exact pair t af lt₁ (unique _ _ (hL (-1) (by decide) (by decide))
    (hL 0 (by decide) (by decide)) (hM (-1) (by decide) (by decide)) (hM 0 (by decide) (by decide)))

/-- Consecutive crossing times paired with their middle depths. -/
def Separated : Int × Int → List (Int × Int) → Prop
  | _, [] => True
  | x, y::ys => x.2+y.2≤y.1-x.1 ∧ Separated y ys

def lastEvent : Int × Int → List (Int × Int) → Int × Int
  | x, [] => x
  | _, y::ys => lastEvent y ys

def depthMass : List (Int × Int) → Int
  | [] => 0
  | y::ys => y.2+depthMass ys

theorem gap_sum (x : Int × Int) (rest : List (Int × Int)) (gaps : Separated x rest) :
    x.2+2*depthMass rest-(lastEvent x rest).2≤(lastEvent x rest).1-x.1 := by
  induction rest generalizing x with
  | nil => simp [depthMass,lastEvent]
  | cons y ys ih =>
    have first : x.2+y.2≤y.1-x.1 := gaps.1
    have remaining := ih y gaps.2
    simp only [depthMass,lastEvent]
    omega

/-- One full period includes the next copy of the first event in rest,
so each depth in one period occurs once in depthMass rest. -/
theorem cyclic_gap_sum (x : Int × Int) (rest : List (Int × Int)) (D : Int)
    (gaps : Separated x rest) (period : lastEvent x rest=(x.1+D,x.2)) :
    2*depthMass rest≤D := by
  have h := gap_sum x rest gaps
  rw [period] at h
  change x.2+2*depthMass rest-x.2≤x.1+D-x.1 at h
  omega

private theorem last_depth_le_mass (x : Int × Int) (rest : List (Int × Int))
    (nonempty : rest≠[]) (nonnegative : ∀ y∈rest,0≤y.2) :
    (lastEvent x rest).2≤depthMass rest := by
  induction rest generalizing x with
  | nil => exact (nonempty rfl).elim
  | cons y ys ih =>
    have head := nonnegative y (by simp)
    by_cases empty : ys=[]
    · subst ys
      simp [lastEvent,depthMass]
    · have tail := ih y empty (fun z hz => nonnegative z (by simp [hz]))
      simp only [lastEvent,depthMass]
      omega

/-- On a single ordered interval, two or more positive crossing events already
give the linear half-bound; joining the two ends of the sweep is unnecessary. -/
theorem interval_gap_sum (x : Int × Int) (rest : List (Int × Int)) (nonempty : rest≠[])
    (nonnegative : ∀ y∈rest,0≤y.2) (gaps : Separated x rest) :
    x.2+depthMass rest≤(lastEvent x rest).1-x.1 := by
  have telescope := gap_sum x rest gaps
  have bound := last_depth_le_mass x rest nonempty nonnegative
  omega

end Erdos132.ProjectionSweep

#print axioms Erdos132.ProjectionSweep.fixed_interior
#print axioms Erdos132.ProjectionSweep.erode_one
#print axioms Erdos132.ProjectionSweep.erode
#print axioms Erdos132.ProjectionSweep.crossing_gap

#print axioms Erdos132.ProjectionSweep.cyclic_gap_sum

#print axioms Erdos132.ProjectionSweep.interval_gap_sum
