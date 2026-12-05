module
prelude
public import ShortPowerWalk

@[expose] public section
namespace Erdos41.PowerTermWalk
open ShortPowerWalk

structure Slot where
  gap : Nat
  plus : Bool

def termValue (D : Nat) (t : Slot) : Int :=
  if t.plus then (mass D t.gap : Int) else -(mass D t.gap : Int)

def lifted (n : Int) (D d : Nat) : Int := n*(3^(D-d):Nat)

def nextCoeff (n : Int) (d : Nat) (t : Slot) : Int :=
  n*(3^(t.gap-d):Nat) + if t.plus then ((2^t.gap:Nat):Int) else -((2^t.gap:Nat):Int)

def Avoid (D : Nat) (s : Int) : List Slot → Prop
  | [] => True
  | t::ts => s+termValue D t≠0 ∧ Avoid D (s+termValue D t) ts

private theorem step_value (D d : Nat) (n : Int) (t : Slot)
    (de : d≤t.gap) (ed : t.gap≤D) :
    lifted n D d+termValue D t = lifted (nextCoeff n d t) D t.gap := by
  have pow : 3^(D-d) = 3^(t.gap-d)*3^(D-t.gap) := by
    rw [←Nat.pow_add]; congr 1 <;> omega
  cases t with
  | mk e b =>
    cases b <;> simp [lifted,nextCoeff,termValue,mass,pow,Int.add_mul,Int.neg_mul,
      Int.natCast_mul,Int.mul_assoc] at *

/-- The lattice invariant required by the quantitative walk follows from
a nonzero partial integer multiple after each exact signed addition. -/
theorem walk_of_list (D k d : Nat) (n : Int) (ts : List Slot)
    (len : ts.length≤k) (bounds : ∀ t∈ts, d≤t.gap ∧ t.gap≤D)
    (ordered : ts.Pairwise (fun x y => x.gap≤y.gap))
    (nz : Avoid D (lifted n D d) ts) :
    Walk D k d (lifted n D d) (lifted n D d+(ts.map (termValue D)).sum) := by
  induction ts generalizing k d n with
  | nil => simpa using Walk.stop (D:=D) k d (lifted n D d)
  | cons t ts ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      have bt := bounds t (by simp)
      have eqn := step_value D d n t bt.1 bt.2
      have nz0 : lifted n D d+termValue D t≠0 := nz.1
      have nc : nextCoeff n d t≠0 := by
        intro hc
        apply nz0
        rw [eqn,hc]
        simp [lifted]
      have lattice : 3^(D-t.gap)≤(lifted n D d+termValue D t).natAbs := by
        rw [eqn]
        simp only [lifted,Int.natAbs_mul,Int.natAbs_natCast]
        have pos := Int.natAbs_pos.mpr nc
        exact Nat.le_mul_of_pos_left _ pos
      have size : (termValue D t).natAbs=mass D t.gap := by
        cases b : t.plus <;> simp [termValue,b]
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
      have later := ih k t.gap (nextCoeff n d t) (by simpa using len)
        (fun x hx => ⟨head x hx,(bounds x (List.mem_cons_of_mem t hx)).2⟩)
        tail (eqn ▸ nz.2)
      have w := Walk.next bt.1 bt.2 size lattice (eqn ▸ later)
      simpa [Int.add_assoc] using w

end Erdos41.PowerTermWalk
#print axioms Erdos41.PowerTermWalk.walk_of_list
