module
prelude
public import RationalGapWalk

@[expose] public section
namespace Erdos41.RationalTermWalk
open RationalGapWalk

structure Slot where
  gap : Nat
  plus : Bool

def termValue (p q D : Nat) (t : Slot) : Int :=
  if t.plus then (mass p q D t.gap : Int) else -(mass p q D t.gap : Int)

def lifted (p : Nat) (n : Int) (D d : Nat) : Int := n*(p^(D-d):Nat)

def nextCoeff (p q : Nat) (n : Int) (d : Nat) (t : Slot) : Int :=
  n*(p^(t.gap-d):Nat) + if t.plus then ((q^t.gap:Nat):Int) else -((q^t.gap:Nat):Int)

def Avoid (p q D : Nat) (s : Int) : List Slot → Prop
  | [] => True
  | t::ts => s+termValue p q D t≠0 ∧ Avoid p q D (s+termValue p q D t) ts

private theorem step_value (p q D d : Nat) (n : Int) (t : Slot)
    (de : d≤t.gap) (ed : t.gap≤D) :
    lifted p n D d+termValue p q D t = lifted p (nextCoeff p q n d t) D t.gap := by
  have pow : p^(D-d) = p^(t.gap-d)*p^(D-t.gap) := by
    have eq : D-d=(t.gap-d)+(D-t.gap) := by omega
    exact (congrArg (fun k => p^k) eq).trans (Nat.pow_add ..)
  cases t with
  | mk e b =>
    cases b <;> simp [lifted,nextCoeff,termValue,mass,pow,Int.add_mul,Int.neg_mul,
      Int.natCast_mul,Int.mul_assoc] at *

/-- The lattice invariant required by the quantitative walk follows from
a nonzero partial integer multiple after each exact signed addition. -/
theorem walk_of_list (p q D k d : Nat) (n : Int) (ts : List Slot)
    (len : ts.length≤k) (bounds : ∀ t∈ts, d≤t.gap ∧ t.gap≤D)
    (ordered : ts.Pairwise (fun x y => x.gap≤y.gap))
    (nz : Avoid p q D (lifted p n D d) ts) :
    Walk p q D k d (lifted p n D d) (lifted p n D d+(ts.map (termValue p q D)).sum) := by
  induction ts generalizing k d n with
  | nil => simpa using Walk.stop (p:=p) (q:=q) (D:=D) k d (lifted p n D d)
  | cons t ts ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      have bt := bounds t (by simp)
      have eqn := step_value p q D d n t bt.1 bt.2
      have nz0 : lifted p n D d+termValue p q D t≠0 := nz.1
      have nc : nextCoeff p q n d t≠0 := by
        intro hc
        apply nz0
        rw [eqn,hc]
        simp [lifted]
      have lattice : p^(D-t.gap)≤(lifted p n D d+termValue p q D t).natAbs := by
        rw [eqn]
        simp only [lifted,Int.natAbs_mul,Int.natAbs_natCast]
        have pos := Int.natAbs_pos.mpr nc
        exact Nat.le_mul_of_pos_left _ pos
      have size : (termValue p q D t).natAbs=mass p q D t.gap := by
        cases b : t.plus <;> simp [termValue,b]
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
      have later := ih k t.gap (nextCoeff p q n d t) (by simpa using len)
        (fun x hx => ⟨head x hx,(bounds x (List.mem_cons_of_mem t hx)).2⟩)
        tail (eqn ▸ nz.2)
      have w := Walk.next bt.1 bt.2 size lattice (eqn ▸ later)
      simpa [Int.add_assoc] using w

end Erdos41.RationalTermWalk
#print axioms Erdos41.RationalTermWalk.walk_of_list
