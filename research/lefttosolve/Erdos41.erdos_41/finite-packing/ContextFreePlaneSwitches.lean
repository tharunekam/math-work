module
prelude
public import Init

@[expose] public section
namespace Erdos41.ContextFreePlaneSwitches

abbrev Point := Nat × Nat × Nat

/-- AABBCC and ABBACC have projection directions in the xy plane and in the
plane spanned by (A,B,0) and the z axis. -/
def firstValue (A B : Nat) (F G : Nat → Nat → Nat) (p : Point) : Nat :=
  F p.1 p.2.1+G (A*p.1+B*p.2.1) p.2.2

theorem first_case (A B : Nat) (hb : 0<B) (F G : Nat → Nat → Nat) :
    ∃ l r : List Point, l.length=2 ∧ r.length=2 ∧ ¬l.Perm r ∧
      (l.map (firstValue A B F G)).sum=(r.map (firstValue A B F G)).sum := by
  let l : List Point := [(0,A,0),(B,0,1)]
  let r : List Point := [(0,A,1),(B,0,0)]
  refine ⟨l,r,rfl,rfl,?_,?_⟩
  · intro rel
    have m : (0,A,0)∈r := rel.subset (by simp [l])
    simp only [r,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    omega
  · simp [l,r,firstValue,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

/-- AABCCB and ABCCBA have directions in the span of (a,b,0) and the z
axis, or the span of the x axis and (0,B,C). -/
def secondValue (a b B C : Nat) (F G : Nat → Nat → Nat) (p : Point) : Nat :=
  F (a*p.1+b*p.2.1) p.2.2+G p.1 (B*p.2.1+C*p.2.2)

theorem second_case (a b B C : Nat) (hb : 0<b) (hB : 0<B)
    (F G : Nat → Nat → Nat) :
    ∃ l r : List Point, l.length=2 ∧ r.length=2 ∧ ¬l.Perm r ∧
      (l.map (secondValue a b B C F G)).sum=(r.map (secondValue a b B C F G)).sum := by
  let l : List Point := [(0,a,B),(b,C,0)]
  let r : List Point := [(b,0,B),(0,a+C,0)]
  refine ⟨l,r,rfl,rfl,?_,?_⟩
  · intro rel
    have m : (0,a,B)∈r := rel.subset (by simp [l])
    simp only [r,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    omega
  · simp [l,r,secondValue,Nat.mul_add,Nat.mul_comm,Nat.add_mul,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

end Erdos41.ContextFreePlaneSwitches
#print axioms Erdos41.ContextFreePlaneSwitches.first_case
#print axioms Erdos41.ContextFreePlaneSwitches.second_case
