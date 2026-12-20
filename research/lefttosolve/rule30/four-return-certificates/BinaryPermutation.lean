prelude
import BinaryTowerAlgebra
import Init.RCases

namespace Rule30BinaryTower

structure FiniteMap (X : Type u) where
  forward : X → X
  backward : X → X
  left : ∀ x, backward (forward x)=x
  right : ∀ x, forward (backward x)=x

namespace FiniteMap

variable {X : Type u}

theorem ext_map {p q : FiniteMap X} (h : ∀ x, p.forward x=q.forward x) : p=q := by
  obtain ⟨f,a,la,ra⟩ := p
  obtain ⟨g,b,lb,rb⟩ := q
  change ∀ x, f x=g x at h
  have he := funext h
  subst g
  have back : a=b := by
    funext x
    calc a x = a (f (b x)) := congrArg a (rb x).symm
         _ = b x := la (b x)
  subst b
  rfl

private def compose (p q : FiniteMap X) : FiniteMap X where
  forward := p.forward ∘ q.forward
  backward := q.backward ∘ p.backward
  left := fun x => by change q.backward (p.backward (p.forward (q.forward x)))=x; rw [p.left,q.left]
  right := fun x => by change p.forward (q.forward (q.backward (p.backward x)))=x; rw [q.right,p.right]

private def reverse (p : FiniteMap X) : FiniteMap X := ⟨p.backward,p.forward,p.right,p.left⟩
private def identity : FiniteMap X := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

instance : BinaryGroup (FiniteMap X) where
  one := identity
  mul := compose
  inv := reverse
  assoc := fun _ _ _ => ext_map (fun _ => rfl)
  one_left := fun _ => ext_map (fun _ => rfl)
  one_right := fun _ => ext_map (fun _ => rfl)
  inv_left := fun p => ext_map p.left
  inv_right := fun p => ext_map p.right

theorem mul_action (g h : FiniteMap X) (x : X) : (g*h).forward x=g.forward (h.forward x) := rfl

theorem inv_action (g : FiniteMap X) (x : X) : (g⁻¹).forward x=g.backward x := rfl

end FiniteMap

private theorem pair_ext {A : Type u} {B : Type v} {x y : A × B} (l : x.1=y.1) (r : x.2=y.2) : x=y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change a=c at l
  change b=d at r
  cases l
  cases r
  rfl

instance product_binary_group (A : Type u) (B : Type v) [BinaryGroup A] [BinaryGroup B] :
    BinaryGroup (A × B) where
  one := (1,1)
  mul := fun a b => (a.1*b.1,a.2*b.2)
  inv := fun a => (a.1⁻¹,a.2⁻¹)
  assoc := fun a b c => pair_ext (BinaryGroup.assoc a.1 b.1 c.1) (BinaryGroup.assoc a.2 b.2 c.2)
  one_left := fun a => pair_ext (BinaryGroup.one_left a.1) (BinaryGroup.one_left a.2)
  one_right := fun a => pair_ext (BinaryGroup.one_right a.1) (BinaryGroup.one_right a.2)
  inv_left := fun a => pair_ext (BinaryGroup.inv_left a.1) (BinaryGroup.inv_left a.2)
  inv_right := fun a => pair_ext (BinaryGroup.inv_right a.1) (BinaryGroup.inv_right a.2)

structure Phase where
  bit : Bool

instance : BinaryGroup Phase where
  one := ⟨false⟩
  mul := fun x y => ⟨Bool.xor x.bit y.bit⟩
  inv := id
  assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  one_left := by rintro ⟨a⟩; cases a <;> rfl
  one_right := by rintro ⟨a⟩; cases a <;> rfl
  inv_left := by rintro ⟨a⟩; cases a <;> rfl
  inv_right := by rintro ⟨a⟩; cases a <;> rfl

#print axioms FiniteMap.ext_map
#print axioms FiniteMap.mul_action
#print axioms product_binary_group

end Rule30BinaryTower
