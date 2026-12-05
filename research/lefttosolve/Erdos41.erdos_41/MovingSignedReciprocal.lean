module
prelude
public import MovingSignedScaleCount

@[expose] public section
namespace Erdos41.MovingSignedReciprocal
open CrossingHorizon WideDyadicHarmonic MovingSignedCells MovingSignedPacking

/-- Integer form of the sum of reciprocal local gap bounds. A common
rounding scale T is arbitrary, so denominators may differ at every site. -/
theorem transfer (ms : List Nat) (B : Nat → Nat) (H T : Nat) (hp : 0<H)
    (pos : ∀m∈ms,0<m ∧ 0<B m) (area : measure ms (fun m => m*m)≤H)
    (packed : measure ms (fun m => m*m*(H/(B m*(m*m))))≤H) :
    measure ms (fun m => T/(B m))≤2*T := by
  let w := fun m => m*m*(H/(B m*(m*m)))
  have one (m : Nat) (hm : m∈ms) : H*(T/(B m))≤T*w m+T*(m*m) := by
    obtain ⟨mp,Bp⟩ := pos m hm
    have den := Nat.mul_pos Bp (Nat.mul_pos mp mp)
    have d := Nat.mod_add_div H (B m*(m*m))
    have rem := Nat.mod_lt H den
    have eq : B m*(m*m)*(H/(B m*(m*m)))=B m*w m := by dsimp only [w]; ac_rfl
    rw [eq] at d
    have rounded : H≤B m*(w m+m*m) := by rw [Nat.mul_add]; omega
    have part := Nat.mul_le_mul_right (T/(B m)) rounded
    have paid := Nat.mul_le_mul_left (w m+m*m) (Nat.div_mul_le_self T (B m))
    have eq2 : B m*(w m+m*m)*(T/(B m))=(w m+m*m)*(T/(B m)*B m) := by ac_rfl
    rw [eq2] at part
    have out := Nat.le_trans part paid
    rwa [Nat.mul_comm (w m+m*m) T,Nat.mul_add] at out
  have all_ := StretchSums.mono ms (fun m => H*(T/(B m))) (fun m => T*w m+T*(m*m)) one
  rw [measure_mul,StretchSums.add,measure_mul,measure_mul] at all_
  have cap_ := Nat.le_trans all_ (Nat.add_le_add (Nat.mul_le_mul_left T packed) (Nat.mul_le_mul_left T area))
  have eq : T*H+T*H=H*(2*T) := by grind only
  rw [eq] at cap_
  exact Nat.le_of_mul_le_mul_left cap_ hp

/-- Distinct signed triples in one common integer interval pay for
the reciprocal of every normalized gap width simultaneously. -/
theorem budget (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (H T : Nat) (hp : 0<H) (ms : List Nat) (B : Nat → Nat) (nd : ms.Nodup)
    (separate : ∀m∈ms,∀n∈ms,m≠n → 3*m≤2*n ∨ 3*n≤2*m)
    (area : measure ms (fun m => m*m)≤H) (Bp : ∀m∈ms,0<B m)
    (good : ∀m∈ms,Good f H m (B m*(m*m))) : measure ms (fun m => T/(B m))≤2*T := by
  let site := fun m : Nat => (m,B m*(m*m))
  let ss := ms.map site
  have nds : ss.Nodup := by
    apply List.pairwise_map.mpr; apply List.Pairwise.imp _ nd
    intro m n ne eq; exact ne (congrArg (fun z : Scale => z.1) eq)
  have sep : disjoint ss := by
    intro s hs w hw ne i sl sh wl wh
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hs
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hw
    have dis := separate m hm n hn (fun eq => ne (eq ▸ rfl))
    change 2*m≤i at sl; change i<3*m at sh; change 2*n≤i at wl; change i<3*n at wh
    omega
  have count_ := MovingSignedPacking.budget f inc valid H ss nds sep (by
    intro x hx; obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx; exact good m hm)
  change measure (ms.map site) _≤H at count_
  rw [StretchSums.map] at count_
  exact transfer ms B H T hp (fun m hm => ⟨(good m hm).1,Bp m hm⟩) area count_

end Erdos41.MovingSignedReciprocal
#print axioms Erdos41.MovingSignedReciprocal.transfer
#print axioms Erdos41.MovingSignedReciprocal.budget
