prelude
import Init.Classical
import Init.Data.Bool

namespace Rule30BinaryTower

/-- The word operations needed to detect proper subgroups through binary
stabilizers. No finiteness or choice of a full multiplication table is needed. -/
class BinaryGroup (A : Type u) extends Mul A, One A, Inv A where
  assoc : ∀ x y z : A, (x*y)*z=x*(y*z)
  one_left : ∀ x : A, 1*x=x
  one_right : ∀ x : A, x*1=x
  inv_left : ∀ x : A, x⁻¹*x=1
  inv_right : ∀ x : A, x*x⁻¹=1

variable {A : Type u} [BinaryGroup A]

structure Closed (P : A → Prop) : Prop where
  unit : P 1
  mul : ∀ {x y}, P x → P y → P (x*y)
  inv : ∀ {x}, P x → P x⁻¹

abbrev Character (P : A → Prop) (f : A → Bool) : Prop :=
  ∀ x y, P x → P y → f (x*y)=Bool.xor (f x) (f y)

def conj (h x : A) : A := (h*x)*h⁻¹
def kernel (P : A → Prop) (c : A → Bool) : A → Prop := fun x => P x ∧ c x=false

private theorem collapse_left (h x : A) : h⁻¹*(h*x)=x := by
  rw [←BinaryGroup.assoc,BinaryGroup.inv_left,BinaryGroup.one_left]

private theorem collapse_right (h x : A) : h*(h⁻¹*x)=x := by
  rw [←BinaryGroup.assoc,BinaryGroup.inv_right,BinaryGroup.one_left]

theorem conj_mul (h x y : A) : conj h (x*y)=conj h x*conj h y := by
  simp only [conj,BinaryGroup.assoc,collapse_left]

theorem inv_product (x y : A) : (x*y)⁻¹=y⁻¹*x⁻¹ := by
  calc
    (x*y)⁻¹ = (x*y)⁻¹*((x*y)*(y⁻¹*x⁻¹)) := by
      rw [BinaryGroup.assoc,collapse_right,BinaryGroup.inv_right,BinaryGroup.one_right]
    _ = _ := collapse_left (x*y) _

theorem conj_twice (h x : A) : conj h (conj h x)=conj (h*h) x := by
  simp only [conj,inv_product,BinaryGroup.assoc]

theorem closed_conj {P : A → Prop} (hp : Closed P) {h x : A} (hh : P h) (hx : P x) :
    P (conj h x) := hp.mul (hp.mul hh hx) (hp.inv hh)

theorem char_one {P : A → Prop} (hp : Closed P) {c : A → Bool} (hc : Character P c) : c 1=false := by
  have h := hc 1 1 hp.unit hp.unit
  rw [BinaryGroup.one_left] at h
  cases he : c 1 <;> simp_all

theorem char_inv {P : A → Prop} (hp : Closed P) {c : A → Bool} (hc : Character P c)
    {x : A} (hx : P x) : c x⁻¹=c x := by
  have h := hc x⁻¹ x (hp.inv hx) hx
  rw [BinaryGroup.inv_left,char_one hp hc] at h
  cases a : c x⁻¹ <;> cases b : c x <;> simp_all

theorem char_conj {P : A → Prop} (hp : Closed P) {c : A → Bool} (hc : Character P c)
    {h x : A} (hh : P h) (hx : P x) : c (conj h x)=c x := by
  rw [conj,hc _ _ (hp.mul hh hx) (hp.inv hh),hc _ _ hh hx,char_inv hp hc hh]
  cases c h <;> cases c x <;> rfl

theorem kernel_closed {P : A → Prop} (hp : Closed P) {c : A → Bool} (hc : Character P c) :
    Closed (kernel P c) where
  unit := ⟨hp.unit,char_one hp hc⟩
  mul := fun hx hy => ⟨hp.mul hx.1 hy.1,by rw [hc _ _ hx.1 hy.1,hx.2,hy.2]; rfl⟩
  inv := fun hx => ⟨hp.inv hx.1,(char_inv hp hc hx.1).trans hx.2⟩

theorem kernel_conj {P : A → Prop} (hp : Closed P) {c : A → Bool} (hc : Character P c)
    {h x : A} (hh : P h) (hx : kernel P c x) : kernel P c (conj h x) :=
  ⟨closed_conj hp hh hx.1,(char_conj hp hc hh hx.1).trans hx.2⟩

#print axioms conj_twice
#print axioms char_inv
#print axioms char_conj
#print axioms kernel_closed

end Rule30BinaryTower
