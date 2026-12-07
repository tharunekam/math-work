import Mathlib

/-! An elementary integral quadratic coordinate chart at a ramified prime.
The graph is defined on actual elements of K. Its second coordinate is proved
unique before the residue map is defined; no choice of presentation changes
the specialization of any rotation. -/
namespace Erdos132.QuadraticSignMap
variable {K F : Type*} [Field K] [Field F]

def Graph (w : K) (t : F) (x : K) (s : F) : Prop :=
  ∃ a b c : ℤ,(c:F)≠0 ∧ (c:K)*x=(a:K)+(b:K)*w ∧
    (c:F)*s=(a:F)+(b:F)*t

def Independent (w : K) : Prop :=
  ∀a b : ℤ,(a:K)+(b:K)*w=0→a=0 ∧ b=0

theorem unique {w : K} {t : F} (basis : Independent w) {x : K} {s r : F}
    (h : Graph w t x s) (j : Graph w t x r) : s=r := by
  obtain ⟨a,b,c,nz,eq,ev⟩ := h
  obtain ⟨A,B,C,nZ,eQ,eV⟩ := j
  have coeff : (((C*a-c*A:ℤ):K))+((C*b-c*B:ℤ):K)*w=0 := by
    push_cast
    linear_combination (c:K)*eQ-(C:K)*eq
  obtain ⟨e₁,e₂⟩ := basis _ _ coeff
  have a₀ := congrArg (fun z : ℤ => (z:F)) e₁
  have b₀ := congrArg (fun z : ℤ => (z:F)) e₂
  dsimp only at a₀ b₀
  push_cast at a₀ b₀
  apply mul_left_cancel₀ (mul_ne_zero nz nZ)
  linear_combination (C:F)*ev-(c:F)*eV+a₀+t*b₀

theorem graph_zero (w : K) (t : F) : Graph w t 0 0 :=
  ⟨0,0,1,by simp,by simp,by simp⟩

theorem graph_one (w : K) (t : F) : Graph w t 1 1 :=
  ⟨1,0,1,by simp,by simp,by simp⟩

theorem graph_add {w : K} {t : F} {x y : K} {s r : F}
    (h : Graph w t x s) (j : Graph w t y r) : Graph w t (x+y) (s+r) := by
  obtain ⟨a,b,c,nz,eq,ev⟩ := h
  obtain ⟨A,B,C,nZ,eQ,eV⟩ := j
  refine ⟨C*a+c*A,C*b+c*B,c*C,?_,?_,?_⟩
  · simpa only [Int.cast_mul] using mul_ne_zero nz nZ
  · push_cast; linear_combination (C:K)*eq+(c:K)*eQ
  · push_cast; linear_combination (C:F)*ev+(c:F)*eV

theorem graph_neg {w : K} {t : F} {x : K} {s : F} (h : Graph w t x s) :
    Graph w t (-x) (-s) := by
  obtain ⟨a,b,c,nz,eq,ev⟩ := h
  refine ⟨-a,-b,c,nz,?_,?_⟩
  · push_cast; linear_combination -eq
  · push_cast; linear_combination -ev

theorem graph_mul {w : K} {t : F} (d : ℤ) (hw : w^2= -(d:K)) (ht : t^2= -(d:F))
    {x y : K} {s r : F} (h : Graph w t x s) (j : Graph w t y r) :
    Graph w t (x*y) (s*r) := by
  obtain ⟨a,b,c,nz,eq,ev⟩ := h
  obtain ⟨A,B,C,nZ,eQ,eV⟩ := j
  refine ⟨a*A-d*b*B,a*B+b*A,c*C,?_,?_,?_⟩
  · simpa only [Int.cast_mul] using mul_ne_zero nz nZ
  · push_cast
    calc
      _ = ((c:K)*x)*((C:K)*y) := by ring
      _ = _ := by rw [eq,eQ]; linear_combination (b:K)*(B:K)*hw
  · push_cast
    calc
      _ = ((c:F)*s)*((C:F)*r) := by ring
      _ = _ := by rw [ev,eV]; linear_combination (b:F)*(B:F)*ht

def chart (w : K) (t : F) (d : ℤ) (hw : w^2= -(d:K)) (ht : t^2= -(d:F)) : Subring K where
  carrier := {x | ∃s,Graph w t x s}
  zero_mem' := ⟨0,graph_zero _ _⟩
  one_mem' := ⟨1,graph_one _ _⟩
  add_mem' := by rintro _ _ ⟨s,h⟩ ⟨r,j⟩; exact ⟨s+r,graph_add h j⟩
  neg_mem' := by rintro _ ⟨s,h⟩; exact ⟨-s,graph_neg h⟩
  mul_mem' := by rintro _ _ ⟨s,h⟩ ⟨r,j⟩; exact ⟨s*r,graph_mul d hw ht h j⟩

noncomputable def value (w : K) (t : F) (d : ℤ) (hw : w^2= -(d:K)) (ht : t^2= -(d:F))
    (z : chart w t d hw ht) : F := Classical.choose z.property

theorem value_spec (w : K) (t : F) (d : ℤ) (hw : w^2= -(d:K)) (ht : t^2= -(d:F))
    (z : chart w t d hw ht) : Graph w t (z:K) (value w t d hw ht z) :=
  Classical.choose_spec z.property

noncomputable def reduction (w : K) (t : F) (d : ℤ) (hw : w^2= -(d:K)) (ht : t^2= -(d:F))
    (basis : Independent w) : chart w t d hw ht →+* F where
  toFun := value w t d hw ht
  map_zero' := unique basis (value_spec _ _ _ _ _ _) (graph_zero w t)
  map_one' := unique basis (value_spec _ _ _ _ _ _) (graph_one w t)
  map_add' x y := unique basis (value_spec _ _ _ _ _ _) (graph_add (value_spec _ _ _ _ _ x) (value_spec _ _ _ _ _ y))
  map_mul' x y := unique basis (value_spec _ _ _ _ _ _) (graph_mul d hw ht (value_spec _ _ _ _ _ x) (value_spec _ _ _ _ _ y))

/-- A norm-one quadratic integer fraction maps to a sign under the repeated
root specialization. This is a single homomorphism for every such rotation. -/
theorem signed {w : K} {t : F} {d : ℤ} (hw : w^2= -(d:K)) (ht : t^2= -(d:F))
    (basis : Independent w) (square : t^2=(d:F)) (twice : 2*t=0)
    {x : K} (a b c : ℤ) (nz : (c:F)≠0) (physical : (c:K)*x=(a:K)+(b:K)*w)
    (norm : a^2+d*b^2=c^2) :
    ∃z : chart w t d hw ht,(z:K)=x ∧
      (reduction w t d hw ht basis z=1 ∨ reduction w t d hw ht basis z= -1) := by
  let s := ((a:F)+(b:F)*t)/(c:F)
  have coord : (c:F)*s=(a:F)+(b:F)*t := by dsimp [s]; field_simp
  have rep : Graph w t x s := ⟨a,b,c,nz,physical,coord⟩
  let z : chart w t d hw ht := ⟨x,⟨s,rep⟩⟩
  have ev : reduction w t d hw ht basis z=s := unique basis (value_spec w t d hw ht z) rep
  have n := congrArg (fun j : ℤ => (j:F)) norm
  dsimp only at n
  push_cast at n
  have q : ((a:F)+(b:F)*t)^2=(c:F)^2 := by
    linear_combination n+(b:F)^2*square+(a:F)*(b:F)*twice
  have sq : s^2=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    rw [←mul_pow,coord,q,mul_one]
  have fact : (s-1)*(s+1)=0 := by linear_combination sq
  refine ⟨z,rfl,?_⟩
  rw [ev]
  rcases mul_eq_zero.mp fact with plus|minus
  · exact .inl (sub_eq_zero.mp plus)
  · right; linear_combination minus

end Erdos132.QuadraticSignMap
#print axioms Erdos132.QuadraticSignMap.unique
#print axioms Erdos132.QuadraticSignMap.reduction
#print axioms Erdos132.QuadraticSignMap.signed
