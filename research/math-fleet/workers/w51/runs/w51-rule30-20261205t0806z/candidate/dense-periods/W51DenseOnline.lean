import W51DenseGame
import W51Word13Physical

namespace W51.DenseOnline

open W51.DenseGate W51.Word13

/-- Three bits per state and current response mode. Four marks a state
where the three-error guarantee cannot be maintained in that mode. -/
private def weights : Nat := 0x4830804804805404804804804830804805104804804830804830804805105404804804805404804805104804830804800000124050100000100000100000124000c00000101400100000124050c00000100000100000124000c24000100000c20121c21c44344120220144c20120b20a20c70a20220a20c20121c21c44c44120220144c44120270a21c21c20221c20c20121c21c44344120220120c20120b20120c44120220a20c20121c21c44c44120220120c44120244121c21c20221c20c20121c20a44320120220144c20120220a20c70a20220a20c20121c20a44c20120220144c20120270a21c20a20220a20c20120b21c20344120220120c20120b20120344120220120c20120b21c20344120220120c44120244121c21c20221c20c20121c20a44320120220120420120220120c20120220a20c20121c20a44c20120220120420120220120c20a20220a20c24024a24024224024124024c24024124024248024124024424024a24024224024124024c24024148025c24024124024c30031c70000c30030c70000930031430000c30070c30000930031c70000c30030c70000930030c30000c70050c30000924031c30000c24030c70000024030c30000c30070c30000024031c30000c24030c70000024030c30000c30050c30000000030c30000c00030970000000030c30000c30070930000000030c30000c00030970000000030930000c30030930000000024c30000c00024030000000024c30000c30030024000000024c30000c00024030000000024030000c30030024000000000c30000900000030000000000c30000930030000000000000c30000900000030000000000030000930030000000000000c24000000000030000000000c24000024030000000000000c240000000000300000000000240000240300000000000009000000000000300000000009000000000300000000000009000000000000300000000000000000000300000000

def weight (i x : Nat) (m : Bool) : Nat :=
  (weights >>> (3*(2*(64*i+x)+m.toNat)))%8

def initial (i x : Nat) : Bool := decide (weight i x true<weight i x false)

def choose (j y : Nat) (m : Bool) : Bool := m && decide (weight j y true<weight j y false)

def Safe (i x : Nat) (z wait m : Bool) : Prop :=
  let j := nextPhase i wait
  let y := step (centerBit i) z x
  let k := choose j y m
  weight i x m≤3 →
    weight j y k + (if gate i x≠prediction m i then 1 else 0) ≤ weight i x m ∧
    (weight j y k+k.toNat)+cost i x m k ≤ weight i x m+m.toNat

instance (i x : Nat) (z wait m : Bool) : Decidable (Safe i x z wait m) := by
  unfold Safe; infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
private theorem table : ∀ (i : Fin 15) (x : Fin 64) (z wait m : Bool), Safe i.val x.val z wait m :=
  by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem starts : ∀ (i : Fin 15) (x : Fin 64), weight i.val x.val (initial i.val x.val)≤3 :=
  by decide +kernel

set_option maxRecDepth 10000 in
private theorem block_start : ∀ (x : Fin 64),
    weight 0 x.val (initial 0 x.val)≤1 ∧
    weight 0 x.val (initial 0 x.val)+(initial 0 x.val).toNat≤2 := by decide +kernel

/-- The mode at time k uses only the current and previous strip states. -/
def monitor (phase row : Nat → Nat) : Nat → Bool
  | 0 => initial (phase 0) (row 0)
  | k+1 => choose (phase (k+1)) (row (k+1)) (monitor phase row k)

private theorem accumulate (v : Nat → Nat) (bad : Nat → Bool) (K : Nat)
    (init : v 0≤K) (step_ : ∀ t, v (t+1)+(if bad t then 1 else 0)≤v t) :
    ∀ A n, exceptions bad A n≤K := by
  have bounded (t : Nat) : v t≤K := by
    induction t with
    | zero => exact init
    | succ t ih => have := step_ t; omega
  intro A n
  have sum (j : Nat) : exceptions bad A j + v (A+j)≤v A := by
    induction j with
    | zero => simp [exceptions]
    | succ j ih =>
      have := step_ (A+j)
      rw [exceptions]
      change exceptions bad A j + (if bad (A+j) then 1 else 0) + v (A+j+1)≤v A
      omega
  have := sum n
  have := bounded A
  omega

/-- The monitor switches only from true to false. On every window it
makes at most three wrong readings and at most four combined exceptions
when the single possible mode change is also charged. -/
theorem budget (phase row : Nat → Nat) (bound : ∀ t, phase t<15) (fits : ∀ t, row t<64)
    (path : ∀ t, ∃ wait z, phase (t+1)=nextPhase (phase t) wait ∧
      row (t+1)=step (centerBit (phase t)) z (row t)) :
    (∀ t, monitor phase row (t+1)=true → monitor phase row t=true) ∧
    (∀ A n, exceptions (fun t => decide (gate (phase t) (row t)≠
      prediction (monitor phase row t) (phase t))) A n≤(if phase 0=0 then 1 else 3)) ∧
    (∀ A n, exceptions (fun t => decide (monitor phase row t≠monitor phase row (t+1) ∨
      gate (phase t) (row t)≠prediction (monitor phase row t) (phase t))) A n≤(if phase 0=0 then 2 else 4)) := by
  let m := monitor phase row
  let v (t : Nat) := weight (phase t) (row t) (m t)
  let wrong (t : Nat) := decide (gate (phase t) (row t)≠prediction (m t) (phase t))
  let bad (t : Nat) := decide (m t≠m (t+1) ∨ gate (phase t) (row t)≠prediction (m t) (phase t))
  have one (t : Nat) (small : v t≤3) :
      v (t+1)+(if wrong t then 1 else 0)≤v t ∧
      (v (t+1)+(m (t+1)).toNat)+(if bad t then 1 else 0)≤v t+(m t).toNat := by
    obtain ⟨w,z,nxt,upd⟩ := path t
    have h := table ⟨phase t,bound t⟩ ⟨row t,fits t⟩ z w (m t) small
    have modeStep : m (t+1)=choose (phase (t+1)) (row (t+1)) (m t) := rfl
    simpa only [v,cost,wrong,bad,modeStep,nxt,upd,decide_eq_true_eq] using h
  have start : v 0≤3 := starts ⟨phase 0,bound 0⟩ ⟨row 0,fits 0⟩
  have small (t : Nat) : v t≤3 := by
    induction t with
    | zero => exact start
    | succ t ih => have h := (one t ih).1; omega
  have extended : v 0+(m 0).toNat≤4 := by
    cases h : m 0 with
    | false => change v 0+0≤4; omega
    | true => change v 0+1≤4; omega
  have atBlock : phase 0=0 → v 0≤1 ∧ v 0+(m 0).toNat≤2 := by
    intro e
    simpa only [v,m,monitor,e] using block_start ⟨row 0,fits 0⟩
  have basic : v 0≤(if phase 0=0 then 1 else 3) := by
    split <;> first | exact (atBlock (by assumption)).1 | exact start
  have joint : v 0+(m 0).toNat≤(if phase 0=0 then 2 else 4) := by
    split <;> first | exact (atBlock (by assumption)).2 | exact extended
  refine ⟨?_,accumulate v wrong _ basic (fun t => (one t (small t)).1),
    accumulate (fun t => v t+(m t).toNat) bad _ joint (fun t => (one t (small t)).2)⟩
  intro t
  change choose (phase (t+1)) (row (t+1)) (m t)=true → m t=true
  unfold choose
  cases m t <;> simp

/-- The two-mask, single-switch representation with at most three wrong
ticks holds for each actual Rule 30 history carrying the dense clock. -/
theorem physical_budget (s : Nat → Int → Bool) (update : Evolves s) (N : Nat)
    (phase : Nat → Nat) (bound : ∀ t, phase t<15)
    (route : ∀ t, ∃ wait, phase (t+1)=nextPhase (phase t) wait)
    (center : ∀ t, s (N+t) 0=centerBit (phase t)) :
    ∃ mode : Nat → Bool, (∀ t, mode (t+1)=true → mode t=true) ∧
      (∀ A n, exceptions (fun t => decide ((s (N+t) 0 || s (N+t) 1)≠prediction (mode t) (phase t))) A n≤(if phase 0=0 then 1 else 3)) ∧
      (∀ A n, exceptions (fun t => decide (mode t≠mode (t+1) ∨
        (s (N+t) 0 || s (N+t) 1)≠prediction (mode t) (phase t))) A n≤(if phase 0=0 then 2 else 4)) := by
  let row (t : Nat) := encode (s (N+t) 1) (s (N+t) 2) (s (N+t) 3)
    (s (N+t) 4) (s (N+t) 5) (s (N+t) 6)
  have fits (t : Nat) : row t<64 := encode_bound _ _ _ _ _ _
  have actual (t : Nat) : ∃ w z, phase (t+1)=nextPhase (phase t) w ∧
      row (t+1)=step (centerBit (phase t)) z (row t) := by
    obtain ⟨w,h⟩ := route t
    refine ⟨w,s (N+t) 7,h,?_⟩
    unfold row
    rw [show N+(t+1)=N+t+1 by omega,update (N+t) 1,update (N+t) 2,update (N+t) 3,
      update (N+t) 4,update (N+t) 5,update (N+t) 6,←center t]
    exact encode_step _ _ _ _ _ _ _ _
  have reads (t : Nat) : gate (phase t) (row t)=(s (N+t) 0 || s (N+t) 1) := by
    unfold gate row
    rw [first_bit,center t]
  exact ⟨monitor phase row,by simpa only [reads] using budget phase row bound fits actual⟩

#print axioms budget
#print axioms physical_budget
end W51.DenseOnline
