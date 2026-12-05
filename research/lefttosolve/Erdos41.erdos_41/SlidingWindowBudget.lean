module
prelude
public import SlidingStretchFamily
public import StretchDyadic

@[expose] public section
namespace Erdos41.SlidingWindowBudget
open CrossingBoxes CrossingHorizon WideDyadicHarmonic StretchFamilies StretchDyadic
open SlidingStretchSize SlidingStretchLocal SlidingStretchFamily
open CubicDeletionBox (pick pick_mem pick_nodup)

def favorable (f : Nat → Nat) (K P : Nat) (w : Scale) := ∃b,SlidingStretchLocal.count f K w.1 b<P
noncomputable def windowsWithFew (f : Nat → Nat) (K P u b : Nat) := pick (favorable f K P) (windows u b)

theorem constant_charge (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d P K X : Nat} (dp : 0<d) (pp : 0<P) (xp : 0<X) (cap : ∀i,f i≤(d*(i+1))^3)
    (ws : List Scale) (nd : ws.Nodup) (separate : anchor_disjoint d P ws)
    (size : ∀w∈ws,4096*d*P≤w.1 ∧ 256*P*w.2≤w.1 ∧ w.1*w.1*w.2=X)
    (chosen : ∀w∈ws,favorable f K P w) :
    ws.length≤524288*d*P*(K+1) := by
  classical
  let origin := fun w => if yes : favorable f K P w then Classical.choose yes else 0
  have works (w : Scale) (hw : w∈ws) : SlidingStretchLocal.count f K w.1 (origin w)<P := by
    simpa only [origin,dif_pos (chosen w hw)] using Classical.choose_spec (chosen w hw)
  let W := fun x : Entry => anchor d P x.1.1*extent x.2.2*x.1.2
  let T := fun w => measure (useful f K P w.1 (origin w)) (fun u => W (w,u))
  have each := StretchSums.mono ws (fun _ => X) (fun w => 524288*d*P*T w) (fun w hw =>
    pay f dp pp (size w hw).1 (size w hw).2.1 (size w hw).2.2 (works w hw))
  have count (xs : List Scale) : measure xs (fun _ => X)=X*xs.length := by
    induction xs with
    | nil => simp [WideDyadicHarmonic.measure]
    | cons x xs ih => change X+measure xs (fun _ => X)=X*(xs.length+1); rw [ih,Nat.mul_succ,Nat.add_comm]
  rw [count,measure_mul] at each
  have packed := packing (K:=K) f inc valid dp pp cap origin ws nd separate size
  change measure (family ws (fun w => useful f K P w.1 (origin w))) W≤K*X+1 at packed
  rw [StretchSums.fibers] at packed
  have capX : K*X+1≤(K+1)*X := by rw [Nat.succ_mul K X]; omega
  have final := Nat.le_trans each (Nat.mul_le_mul_left (524288*d*P) (Nat.le_trans packed capX))
  have turn : 524288*d*P*((K+1)*X)=X*(524288*d*P*(K+1)) := by ac_rfl
  rw [turn] at final
  exact Nat.le_of_mul_le_mul_left final xp

private theorem separated_anchors (d P a b : Nat) (less : a<b) : 2*anchor d P (2^a)≤anchor d P (2^b) := by
  have pow := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤b by omega)
  rw [Nat.pow_succ,Nat.mul_comm (2^a) 2] at pow
  exact Nat.le_trans (double_anchor d P (2^a)) (Nat.div_le_div_right pow)

/-- Every scale counted here may select its own witnessing rank window,
with arbitrary overlap of those windows between different exponents. -/
theorem piece (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d P K : Nat} (dp : 0<d) (pp : 0<P) (cap : ∀i,f i≤(d*(i+1))^3) (u b : Nat) (bu : b≤u)
    (large : 4096*d*P≤2^(u-b)) (offset : 256*P*4^b≤2^(u-b)) :
    (windowsWithFew f K P u b).length≤524288*d*P*(K+1) := by
  let xs := windowsWithFew f K P u b
  have source (w : Scale) (hw : w∈xs) := (pick_mem.mp hw).1
  have apart : anchor_disjoint d P xs := by
    intro w hw t ht different i wl wh tl th
    obtain ⟨j,jb,rfl⟩ := mem.mp (source w hw)
    obtain ⟨k,kb,rfl⟩ := mem.mp (source t ht)
    have jk : j≠k := fun e => different (e ▸ rfl)
    change anchor d P (2^(u-j))≤i at wl; change i<2*anchor d P (2^(u-j)) at wh
    change anchor d P (2^(u-k))≤i at tl; change i<2*anchor d P (2^(u-k)) at th
    by_cases order : j<k
    · have gap := separated_anchors d P (u-k) (u-j) (by omega); omega
    · have gap := separated_anchors d P (u-j) (u-k) (by omega); omega
  have size (w : Scale) (hw : w∈xs) : 4096*d*P≤w.1 ∧ 256*P*w.2≤w.1 ∧ w.1*w.1*w.2=right u := by
    obtain ⟨j,jb,rfl⟩ := mem.mp (source w hw)
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (show u-b≤u-j by omega)
    have shrunk := Nat.mul_le_mul_left (256*P) (Nat.pow_le_pow_right (by decide : 0<4) jb)
    exact ⟨Nat.le_trans large pow,Nat.le_trans shrunk (Nat.le_trans offset pow),
      (StretchBlockAverages.geometry u j (by omega)).1⟩
  exact constant_charge f inc valid dp pp (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    cap xs (pick_nodup _ (nd _ _)) apart size (fun _ h => (pick_mem.mp h).2)

end Erdos41.SlidingWindowBudget
#print axioms Erdos41.SlidingWindowBudget.constant_charge
#print axioms Erdos41.SlidingWindowBudget.piece
