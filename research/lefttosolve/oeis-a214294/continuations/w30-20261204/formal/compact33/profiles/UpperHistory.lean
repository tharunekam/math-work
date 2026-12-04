import UpperSpill
import UpperEnvelope

set_option maxHeartbeats 150000


/-! Physical column records for an upper cap, including all holes and spill rows. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerPhysical (absCol width)
open CapDP.WeightedSeam

structure Observation where
  holes : Rows
  spill : Rows

def observe (s : Boundary) (g : CapDP.GeometryTransfer.Group) : Observation :=
  ⟨Finset.range 16 \ (s.now∪g.first),emitted (Finset.range 16) s g⟩

inductive HalfHistory : Boundary → List Observation → Boundary → Prop
  | done (s : Boundary) : HalfHistory s [] s
  | step {s last : Boundary} {g : CapDP.GeometryTransfer.Group} {tail : List Observation}
      (pool : g∈groups (tilesAt 16)) (lo : Disjoint s.now g.first) (hi : Disjoint s.next g.middle)
      (more : HalfHistory (advance s g) tail last) : HalfHistory s (observe s g::tail) last

def observations (F : Family) (rev : Bool) : Nat → Nat → List Observation
  | 0, _ => []
  | n+1, c => ⟨localHoles F rev c,actualMask F 16 (absCol rev c)⟩ :: observations F rev n (c+1)

def historyCost : List Observation → Nat
  | [] => 0
  | r::rs => r.holes.card + historyCost rs

theorem observed_cost (F : Family) (rev : Bool) (n c : Nat) :
    historyCost (observations F rev n c)=costFrom F rev n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [observations,historyCost,cost_succ,ih]

theorem recorded_column {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) (hc : c<width rev) :
    observe (state valid rev c) (grp valid rev c) =
      ⟨localHoles F rev c,actualMask F 16 (absCol rev c)⟩ := by
  unfold observe
  rw [registered_charge valid rev c hc,registered_spill valid rev c hc]

theorem recorded_walk {F : Family} (valid : IsPacking 33 F) (rev : Bool) (n c : Nat)
    (scope : c+n≤width rev) :
    HalfHistory (state valid rev c) (observations F rev n c) (state valid rev (c+n)) := by
  induction n generalizing c with
  | zero => exact HalfHistory.done _
  | succ n ih =>
    have hc : c<width rev := by omega
    have rest := ih (c+1) (by omega)
    rw [←step_state valid rev c,show c+1+n=c+(n+1) by omega] at rest
    rw [observations,←recorded_column valid rev c hc]
    exact HalfHistory.step (grp_in valid rev c hc) (group_clear valid rev c).1 (group_clear valid rev c).2 rest

theorem recorded_half {F : Family} (valid : IsPacking 33 F) (rev : Bool) :
    HalfHistory (pending emptyGroup emptyGroup) (observations F rev (width rev) 0) (finish valid rev) := by
  have h := recorded_walk valid rev (width rev) 0 (by omega)
  simpa only [start_state,Nat.zero_add] using h

def westCost (F : Family) : Nat := historyCost (observations F false 16 0)
def eastCost (F : Family) : Nat := historyCost (observations F true 15 0)
def seamCost (F : Family) : Nat := (localHoles F false 16).card+(localHoles F false 17).card

theorem history_ledger {F : Family} (valid : IsPacking 33 F) :
    westCost F+eastCost F+seamCost F = (topHoles F).card := by
  unfold westCost eastCost seamCost
  rw [observed_cost,observed_cost,←seam_card valid]
  exact ledger valid

def Five (w e s : Nat) : Prop :=
  (w=2 ∧ e=2 ∧ s=1) ∨ (w=2 ∧ e=3 ∧ s=0) ∨ (w=3 ∧ e=2 ∧ s=0)

def Six (w e s : Nat) : Prop :=
  (w=2 ∧ e=2 ∧ s=2) ∨ (w=2 ∧ e=3 ∧ s=1) ∨ (w=3 ∧ e=2 ∧ s=1) ∨
  (w=2 ∧ e=4 ∧ s=0) ∨ (w=3 ∧ e=3 ∧ s=0) ∨ (w=4 ∧ e=2 ∧ s=0)

theorem half_floors {F : Family} (valid : IsPacking 33 F) (env : Envelope) :
    2≤westCost F ∧ 2≤eastCost F := by
  unfold westCost eastCost
  rw [observed_cost,observed_cost]
  exact ⟨two_per_half valid env false,two_per_half valid env true⟩

theorem five_strata {F : Family} (valid : IsPacking 33 F) (env : Envelope) (five : (topHoles F).card=5) :
    Five (westCost F) (eastCost F) (seamCost F) := by
  obtain ⟨w,e⟩ := half_floors valid env
  have total := history_ledger valid
  unfold Five
  omega

theorem six_strata {F : Family} (valid : IsPacking 33 F) (env : Envelope) (six : (topHoles F).card=6) :
    Six (westCost F) (eastCost F) (seamCost F) := by
  obtain ⟨w,e⟩ := half_floors valid env
  have total := history_ledger valid
  unfold Six
  omega

/-- Both histories use the same original family and absolute overhang. The
opposing half is reflected only in column coordinates. -/
structure Joined {F : Family} (valid : IsPacking 33 F) : Prop where
  sweeps : ∀ rev, HalfHistory (pending emptyGroup emptyGroup)
    (observations F rev (width rev) 0) (finish valid rev)
  clear16 : Disjoint (finish valid false).now (finish valid true).next
  clear17 : Disjoint (finish valid false).next (finish valid true).now
  holes16 : Finset.range 16 \ ((finish valid false).now∪(finish valid true).next) = localHoles F false 16
  holes17 : Finset.range 16 \ ((finish valid false).next∪(finish valid true).now) = localHoles F false 17
  spill16 : ((finish valid false).now∪(finish valid true).next) \ Finset.range 16 = actualMask F 16 16
  spill17 : ((finish valid false).next∪(finish valid true).now) \ Finset.range 16 = actualMask F 16 17

theorem joined {F : Family} (valid : IsPacking 33 F) : Joined valid :=
  ⟨recorded_half valid,(physical_clear valid).1,(physical_clear valid).2,
   (seam_rows valid).1,(seam_rows valid).2,(seam_spill valid).1,(seam_spill valid).2⟩

theorem five_history {F : Family} (valid : IsPacking 33 F) (env : Envelope) (five : (topHoles F).card=5) :
    Joined valid ∧ Five (westCost F) (eastCost F) (seamCost F) :=
  ⟨joined valid,five_strata valid env five⟩

theorem six_history {F : Family} (valid : IsPacking 33 F) (env : Envelope) (six : (topHoles F).card=6) :
    Joined valid ∧ Six (westCost F) (eastCost F) (seamCost F) :=
  ⟨joined valid,six_strata valid env six⟩

end CapDP.UpperChart
