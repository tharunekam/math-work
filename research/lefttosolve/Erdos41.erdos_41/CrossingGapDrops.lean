module
prelude
public import CrossingGapSpikes

@[expose] public section
namespace Erdos41.CrossingGapDrops
open CrossingHorizon CrossingGapSpikes

private theorem lower_span (f : Nat → Nat) (a n h : Nat)
    (steps : ∀j,j<n → f (a+j)+h≤f (a+j+1)) : f a+n*h≤f (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j lt => steps j (by omega))
    have now := steps n (by omega)
    rw [Nat.succ_mul]
    rw [Nat.add_assoc] at now
    omega

def difference (f : Nat → Nat) (i : Nat) := f (i+1)-f i

/-- Some gap between ranks i and 2i cannot exceed eight times the
uniform cubic coefficient times (i+1)², by summing over the interval. -/
theorem small_ahead (f : Nat → Nat) (D i : Nat) (cap : ∀k,f k≤D*(k+1)^3) :
    ∃j,i≤j ∧ j≤2*i ∧ difference f j≤8*D*(i+1)^2 := by
  apply Classical.byContradiction
  intro none
  let h := 8*D*(i+1)^2
  have all (j : Nat) (lt : j<i+1) : f (i+j)+(h+1)≤f (i+j+1) := by
    have left : i≤i+j := by omega
    have right : i+j≤2*i := by omega
    have no : ¬difference f (i+j)≤h := fun yes => none ⟨i+j,left,right,yes⟩
    dsimp only [difference] at no
    omega
  have total := lower_span f i (i+1) (h+1) all
  have limit := cap (i+(i+1))
  have eq : D*(i+(i+1)+1)^3=(i+1)*h := by dsimp only [h]; grind only
  rw [eq] at limit
  rw [Nat.mul_add,Nat.mul_one] at total
  omega

/-- Any cubic-bounded B₃ sequence has arbitrarily large earlier-to-later
gap ratios with both ranks in [i,2i], arbitrarily far along the sequence. -/
theorem unbounded_drop (f : Nat → Nat) (D : Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun a => ∃i,f i=a)) (cap : ∀i,f i≤D*(i+1)^3) (Q N : Nat) :
    ∃i j,N≤i ∧ i≤j ∧ j≤2*i ∧ Q*difference f j<difference f i := by
  obtain ⟨i,ni,spike⟩ := unbounded_tail f inc valid (8*D*Q) N
  obtain ⟨j,ij,top,small⟩ := small_ahead f D i cap
  have scaled := Nat.mul_le_mul_left Q small
  have eq : Q*(8*D*(i+1)^2)=(8*D*Q)*(i+1)^2 := by ac_rfl
  rw [eq] at scaled
  refine ⟨i,j,ni,ij,top,?_⟩
  dsimp only [difference] at scaled ⊢
  omega

end Erdos41.CrossingGapDrops
#print axioms Erdos41.CrossingGapDrops.small_ahead
#print axioms Erdos41.CrossingGapDrops.unbounded_drop
