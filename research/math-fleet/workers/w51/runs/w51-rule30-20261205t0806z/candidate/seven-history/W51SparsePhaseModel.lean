import W51SparseRankObstruction
import W51WideStrip

/-! A finite phase-row transition certificate excludes its prescribed
center word. Both exterior choices are checked at every represented
row. Strict edges decrease the rank; equality edges preserve a mode
and its masked prediction. -/
namespace W51.SparsePhaseModel
open W51.SevenHistory

structure Model where
  valid : Nat → Nat → Prop
  rank : Nat → Nat → Nat
  mode : Nat → Nat → Nat
  limit : Nat
  read : Nat → Nat → Bool

def Good (m : Model) (p x q y : Nat) (mask : Bool) : Prop :=
  m.rank q y<m.rank p x ∨
    (m.rank q y=m.rank p x ∧ m.mode q y=m.mode p x ∧
      m.mode p x<m.limit ∧ mask=m.read (m.mode p x) p)

def Certificate (m : Model) (n P : Nat) (clock : Nat → Bool) : Prop :=
  ∀ p x, p<P → m.valid p x → ∀ outside,
    let q := (p+1)%P
    let y := W51.WideStrip.next n (clock p) outside x
    m.valid q y ∧ Good m p x q y (clock p || x.testBit 0)

theorem excludes (m : Model) (n P : Nat) (positive : 0<P) (clock : Nat → Bool)
    (certificate : Certificate m n P clock) (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s) (T : Nat)
    (schedule : ∀ t, s (T+t) 0=clock (t%P))
    (init : m.valid 0 (W51.WideStrip.row n s T)) : False := by
  let state (t : Nat) := W51.WideStrip.row n s (T+t)
  have edges (t : Nat) (inState : m.valid (t%P) (state t)) :
      m.valid ((t+1)%P) (state (t+1)) ∧
      Good m (t%P) (state t) ((t+1)%P) (state (t+1)) (s (T+t) 0 || s (T+t) 1) := by
    have step := certificate (t%P) (state t) (Nat.mod_lt _ positive) inState
      (s (T+t) ((n+2 : Nat) : Int))
    change m.valid ((t%P+1)%P) (W51.WideStrip.next n (clock (t%P)) _ (state t)) ∧
      Good m (t%P) (state t) ((t%P+1)%P) (W51.WideStrip.next n (clock (t%P)) _ (state t))
        (clock (t%P) || (state t).testBit 0) at step
    have next : state (t+1)=W51.WideStrip.next n (s (T+t) 0)
        (s (T+t) ((n+2 : Nat) : Int)) (state t) := by
      dsimp only [state]
      rw [show T+(t+1)=T+t+1 by omega,W51.WideStrip.actual_step n s update (T+t)]
    have east : (state t).testBit 0=s (T+t) 1 := W51.WideStrip.row_bit n s (T+t) 0 (by omega)
    rwa [Nat.mod_add_mod,←schedule t,←next,east] at step
  have valid (t : Nat) : m.valid (t%P) (state t) := by
    induction t with
    | zero => simpa [state] using init
    | succ t ih => exact (edges t ih).1
  have period (t : Nat) (late : T≤t) : s (t+P) 0=s t 0 := by
    let i := t-T
    have here : T+i=t := by dsimp only [i]; omega
    have after := schedule (i+P)
    have before := schedule i
    rw [←Nat.add_assoc,here,Nat.add_mod_right] at after
    rw [here] at before
    exact after.trans before.symm
  apply W51.SparseRankObstruction.excludes s start update T P positive period
    (fun t => m.rank (t%P) (state t)) (fun t => m.mode (t%P) (state t)) m.limit m.read
  intro t
  exact (edges t (valid t)).2

#print axioms excludes
end W51.SparsePhaseModel
