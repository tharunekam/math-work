import FormalConjectures.ErdosProblems.«661»

namespace W32CoreFiber

theorem norm_step (x y u v p : ℤ) :
    (x+p*u)^2-(x+p*u)*(y+p*v)+(y+p*v)^2-(x^2-x*y+y^2) =
      p*((2*x-y)*u+(2*y-x)*v+p*(u^2-u*v+v^2)) := by ring

theorem gradient_nonzero {F : Type*} [Field F] (x y : F)
    (htwo : (2 : F) ≠ 0) (hn : x*x-x*y+y*y ≠ 0) :
    2*x-y ≠ 0 ∨ 2*y-x ≠ 0 := by
  by_cases h : 2*x-y = 0
  · right
    intro h'
    have hp : (2 : F)*(x*x-x*y+y*y) = 0 := calc
      _ = x*(2*x-y)+y*(2*y-x) := by ring
      _ = 0 := by simp [h, h']
    exact hn ((mul_eq_zero.mp hp).resolve_left htwo)
  · exact Or.inl h

theorem kernel_det {F : Type*} [Field F] (x y u v s t : F)
    (h : x ≠ 0 ∨ y ≠ 0) (h₁ : x*u+y*v=0) (h₂ : x*s+y*t=0) :
    u*t-v*s=0 := by
  rcases h with hx | hy
  · have hp : x*(u*t-v*s)=0 := calc
      _ = (x*u+y*v)*t-(x*s+y*t)*v := by ring
      _ = 0 := by simp [h₁,h₂]
    exact (mul_eq_zero.mp hp).resolve_left hx
  · have hp : y*(u*t-v*s)=0 := calc
      _ = u*(x*s+y*t)-s*(x*u+y*v) := by ring
      _ = 0 := by simp [h₁,h₂]
    exact (mul_eq_zero.mp hp).resolve_left hy

theorem unique_on_axes {F : Type*} [Field F] (x y z u v : F)
    (hx : x ≠ 0) (hyz : y=0 ∨ z=0) (huv : u=0 ∨ v=0)
    (hn : (x-y)*z ≠ 0) (he : (x-y)*z=(x-u)*v) :
    y=u ∧ z=v := by
  have hz : z ≠ 0 := by
    intro h
    exact hn (by rw [h, mul_zero])
  have hv : v ≠ 0 := by
    intro h
    exact hn (by rw [he, h, mul_zero])
  have hy : y=0 := hyz.resolve_right hz
  have hu : u=0 := huv.resolve_right hv
  subst y
  subst u
  simp only [sub_zero] at he
  have hp : x*(z-v)=0 := by rw [mul_sub, he, sub_self]
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hx)⟩

theorem determinant_factor (p u v s t : ℤ) :
    (p*u)*(p*t)-(p*v)*(p*s)=p^2*(u*t-v*s) := by ring

theorem triple_factor (p u v s t d : ℤ) (h : u*t-v*s=p*d) :
    (p*u)*(p*t)-(p*v)*(p*s)=p^3*d := by
  rw [determinant_factor, h]
  ring

end W32CoreFiber

namespace W32SeparatedCoreWitness

def A : Finset (ℤ × ℤ) := {(-5582,-3543),(-5518,-1711),(-4861,-4923),(-3543,-5582),(-153,4814),(-2238,-5611),(-5518,-3807),(-3543,2039),(-5611,-3373),(-4861,62),(-3807,1711),(-2238,3373),(-153,-4967),(-3807,-5518),(-5611,-2238),(-5582,-2039)}
def B : Finset (ℤ × ℤ) := {(-5314,-4317),(-5633,-3186),(-5186,-4533),(-5314,-997),(-5361,-1138),(-1227,-5389),(-3186,-5633),(-4223,-5361),(-5186,-653),(-3186,2447),(-4223,1138),(-5389,-4162),(-1227,4162),(-5633,-2447),(-5389,-1227),(0,0)}
def sq (a b : ℤ × ℤ) : ℤ :=
    (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)
def zeroCount (p : ℤ) : ℕ :=
    ((A.product B).filter (fun z => sq z.1 z.2 % p = 0)).card

def eligible (a : ℤ × ℤ) : Prop :=
    ((a.1+2*a.2)%7=0 ∨ (a.1+4*a.2)%7=0) ∧
    ((a.1+3*a.2)%13=0 ∨ (a.1+9*a.2)%13=0) ∧
    ((a.1+7*a.2)%19=0 ∨ (a.1+11*a.2)%19=0) ∧
    ((a.1+45*a.2)%109=0 ∨ (a.1+63*a.2)%109=0) ∧
    ((a.1+19*a.2)%127=0 ∨ (a.1+107*a.2)%127=0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exact_palette : A.card=16 ∧ B.card=16 ∧ Disjoint A B ∧
    labels.card=79 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem zero_counts : zeroCount 7=136 ∧ zeroCount 13=136 ∧
    zeroCount 19=136 ∧ zeroCount 109=136 ∧ zeroCount 127=136 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem primitive_pair :
    (39567 : ℤ) ∈ labels ∧ (384475 : ℤ) ∈ labels ∧
    Nat.gcd 39567 384475=1 := by decide

end W32SeparatedCoreWitness
