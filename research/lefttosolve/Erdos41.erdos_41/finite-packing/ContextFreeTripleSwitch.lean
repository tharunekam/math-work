module
prelude
public import Init

@[expose] public section
namespace Erdos41.ContextFreeTripleSwitch

abbrev Point := Nat × Nat × Nat

/-- A single outer pair surrounding two disjoint inner pairs has six
projection directions. The first three depend only on (x,y). The next two
depend only on (a*x+B*y,z). The last includes the outer endpoint. -/
def value (a B t alpha : Nat) (F G : Nat → Nat → Nat) (J : Nat → Nat)
    (p : Point) : Nat :=
  let x:=p.1
  let y:=p.2.1
  let z:=p.2.2
  let common:=a*x+B*y
  F x y+G common z+J (common+t*z+alpha*x)

def left (u v w : Nat) : List Point :=
  [(u,v,0),(u+u,0,w),(0,v+v,w+w)]

def right (u v w : Nat) : List Point :=
  [(u,v,w+w),(u+u,0,0),(0,v+v,w)]

theorem different (u v w : Nat) (hu : 0<u) (hw : 0<w) :
    ¬ (left u v w).Perm (right u v w) := by
  intro p
  have m : (u,v,0)∈right u v w := p.subset (by simp [left])
  simp only [right,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  omega

/-- The switching is independent of the particular digital weights and of
the three enclosing functions. Only two scalar balances enter the proof. -/
theorem sums (a B t alpha u v w : Nat) (F G : Nat → Nat → Nat) (J : Nat → Nat)
    (balanced : a*u=B*v) (outer : alpha*u=t*w) :
    ((left u v w).map (value a B t alpha F G J)).sum =
    ((right u v w).map (value a B t alpha F G J)).sum := by
  let common:=a*u+B*v
  let offset:=alpha*u
  have c0 : a*u+B*v=common := rfl
  have c1 : a*(u+u)+B*0=common := by
    simp only [Nat.mul_add,Nat.mul_zero,Nat.add_zero]
    dsimp [common]
    omega
  have c2 : a*0+B*(v+v)=common := by
    simp only [Nat.mul_add,Nat.mul_zero,Nat.zero_add]
    dsimp [common]
    omega
  have jL0 : common+t*0+alpha*u=common+offset := by simp [offset]
  have jL1 : common+t*w+alpha*(u+u)=common+offset+offset+offset := by
    simp only [Nat.mul_add]
    dsimp [offset]
    omega
  have jL2 : common+t*(w+w)+alpha*0=common+offset+offset := by
    simp only [Nat.mul_add,Nat.mul_zero,Nat.add_zero]
    dsimp [offset]
    omega
  have jR0 : common+t*(w+w)+alpha*u=common+offset+offset+offset := by
    simp only [Nat.mul_add]
    dsimp [offset]
    omega
  have jR1 : common+t*0+alpha*(u+u)=common+offset+offset := by
    simp only [Nat.mul_add,Nat.mul_zero,Nat.add_zero]
    dsimp [offset]
    omega
  have jR2 : common+t*w+alpha*0=common+offset := by
    simp only [Nat.mul_zero,Nat.add_zero]
    dsimp [offset]
    omega
  simp only [left,right,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    value,c0,c1,c2,jL0,jL1,jL2,jR0,jR1,jR2]
  omega

theorem switching (a B t alpha : Nat) (hB : 0<B) (ht : 0<t) (ha : 0<alpha)
    (F G : Nat → Nat → Nat) (J : Nat → Nat) :
    ∃ u v w, ¬ (left u v w).Perm (right u v w) ∧
      ((left u v w).map (value a B t alpha F G J)).sum =
      ((right u v w).map (value a B t alpha F G J)).sum := by
  refine ⟨t*B,a*t,alpha*B,different _ _ _ (Nat.mul_pos ht hB) (Nat.mul_pos ha hB),?_⟩
  apply sums
  · simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  · simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

end Erdos41.ContextFreeTripleSwitch
#print axioms Erdos41.ContextFreeTripleSwitch.switching
