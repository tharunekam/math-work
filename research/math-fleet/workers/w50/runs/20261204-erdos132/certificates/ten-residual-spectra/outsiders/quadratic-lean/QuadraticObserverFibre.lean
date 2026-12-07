import Mathlib

namespace Erdos132.QuadraticObserverFibre

variable {A k : Type*} [CommRing A] [IsDomain A] [Field k]

/-- In the specialization of a quadratic (X-c)^2=q, a simple residual root
separates its two characteristic-zero lifts. An exact double root is unique. -/
theorem unique_lift (φ : A →+* k) (two : (2:k)≠0) {x y c q : A}
    (hx : (x-c)^2=q) (hy : (y-c)^2=q) (same : φ x=φ y)
    (unramified : φ (x-c)≠0 ∨ q=0) : x=y := by
  have product : (x-y)*((x-c)+(y-c))=0 := by
    calc
      _ = (x-c)^2-(y-c)^2 := by ring
      _ = 0 := by rw [hx,hy,sub_self]
  rcases mul_eq_zero.mp product with eq|opposite
  · exact sub_eq_zero.mp eq
  rcases unramified with simple|zero
  · have same' : φ (x-c)=φ (y-c) := by simp only [map_sub,same]
    have opposite' : φ (x-c)+φ (y-c)=0 := by
      simpa only [map_add,map_zero] using congrArg φ opposite
    have impossible : (2:k)*φ (x-c)=0 := by
      rw [two_mul]
      calc
        φ (x-c)+φ (x-c) = φ (x-c)+φ (y-c) := congrArg (fun z => φ (x-c)+z) same'
        _ = 0 := opposite'
    exact False.elim ((mul_ne_zero two simple) impossible)
  · rw [zero] at hx hy
    have x0 : x-c=0 := by
      rw [pow_two] at hx
      exact (mul_eq_zero.mp hx).elim id id
    have y0 : y-c=0 := by
      rw [pow_two] at hy
      exact (mul_eq_zero.mp hy).elim id id
    exact (sub_eq_zero.mp x0).trans (sub_eq_zero.mp y0).symm

/-- The exact field computation supplies t0 common to two descriptions over
two old pins. Simple reduction at each description identifies both points. -/
theorem common_root_lift (φ : A →+* k) (two : (2:k)≠0)
    {x y t₀ c₁ c₂ q₁ q₂ : A}
    (ex : (x-c₁)^2=q₁) (ey : (y-c₂)^2=q₂)
    (et₁ : (t₀-c₁)^2=q₁) (et₂ : (t₀-c₂)^2=q₂)
    (rx : φ x=φ t₀) (ry : φ y=φ t₀)
    (sx : φ (x-c₁)≠0 ∨ q₁=0) (sy : φ (y-c₂)≠0 ∨ q₂=0) : x=y :=
  (unique_lift φ two ex et₁ rx sx).trans (unique_lift φ two ey et₂ ry sy).symm

theorem point_of_parameter {x x' y y' c : A}
    (parameter : x+c*y=x'+c*y') (row : y=y') : (x,y)=(x',y') := by
  subst y'
  have eq : x=x' := add_right_cancel parameter
  rw [eq]

/-- A finite palette disjoint from zero establishes point separation, even when
the coordinates of the observers lie in a quartic extension. -/
theorem separate_by_palette {X Y : Type*} (coords : X→Y) (d : Y→Y→k)
    (self : ∀ y,d y y=0) (palette : Set k) (nonzero : (0:k)∉palette)
    (carried : ∀ x y,x≠y → d (coords x) (coords y)∈palette) :
    Function.Injective coords := by
  intro x y eq
  by_contra ne
  have member := carried x y ne
  rw [eq,self] at member
  exact nonzero member

#print axioms unique_lift
#print axioms common_root_lift
#print axioms separate_by_palette
end Erdos132.QuadraticObserverFibre
