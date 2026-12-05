module
prelude
public import MovingSignedPacking
public import StretchSums

@[expose] public section
namespace Erdos41.MovingSignedScaleCount
open CrossingHorizon WideDyadicHarmonic MovingSignedCells MovingSignedPacking

/-- If all gaps at each selected scale m are bounded by Bm² and the
positional bands are disjoint, at most 2B good scales can be selected.
The common cubic height bound is used to find good scales elsewhere. -/
theorem few (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (H B : Nat) (hp : 0<H) (bp : 0<B) (ms : List Nat) (nd : ms.Nodup)
    (separate : ∀m∈ms,∀n∈ms,m≠n → 3*m≤2*n ∨ 3*n≤2*m)
    (small : measure ms (fun m => m*m)≤H) (good : ∀m∈ms,Good f H m (B*(m*m))) :
    ms.length≤2*B := by
  let site := fun m : Nat => (m,B*(m*m))
  let ss := ms.map site
  have nds : ss.Nodup := by
    apply List.pairwise_map.mpr; apply List.Pairwise.imp _ nd
    intro m n ne eq; exact ne (congrArg (fun z : Scale => z.1) eq)
  have sep : disjoint ss := by
    intro s hs w hw ne i sl sh wl wh
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hs
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hw
    have sep := separate m hm n hn (fun eq => ne (eq ▸ rfl))
    change 2*m≤i at sl; change i<3*m at sh; change 2*n≤i at wl; change i<3*n at wh
    omega
  have packed := budget f inc valid H ss nds sep (by
    intro w hw; obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw; exact good m hm)
  change measure (ms.map site) _≤H at packed
  rw [StretchSums.map] at packed
  let w := fun m => m*m*(H/(B*(m*m)))
  change measure ms w≤H at packed
  have one (m : Nat) (hm : m∈ms) : H≤B*w m+B*(m*m) := by
    have mp := (good m hm).1
    have denom := Nat.mul_pos bp (Nat.mul_pos mp mp)
    have q := Nat.mod_add_div H (B*(m*m))
    have r := Nat.mod_lt H denom
    have eq : B*(m*m)*(H/(B*(m*m)))=B*w m := by dsimp only [w]; ac_rfl
    rw [eq] at q; omega
  have all_ := StretchSums.mono ms (fun _ => H) (fun m => B*w m+B*(m*m)) one
  rw [StretchSums.add,measure_mul,measure_mul] at all_
  have ct (ls : List Nat) : measure ls (fun _ => H)=ls.length*H := by
    induction ls with
    | nil => simp [WideDyadicHarmonic.measure]
    | cons m ls ih => change H+measure ls (fun _ => H)=(ls.length+1)*H; rw [ih,Nat.succ_mul,Nat.add_comm]
  rw [ct] at all_
  have result := Nat.le_trans all_ (Nat.add_le_add (Nat.mul_le_mul_left B packed) (Nat.mul_le_mul_left B small))
  have eq : B*H+B*H=(2*B)*H := by grind only
  rw [eq] at result
  exact Nat.le_of_mul_le_mul_right result hp

end Erdos41.MovingSignedScaleCount
#print axioms Erdos41.MovingSignedScaleCount.few
