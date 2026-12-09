import Mathlib.Tactic

namespace BealFiveThree.FrobeniusQuotient

variable {K V U : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

/-- Apply the quadratic T²+cT+d to an endomorphism. -/
def quadratic (A : V →ₗ[K] V) (c d : K) (x : V) : V :=
  A (A x) + c • A x + d • x

theorem quadratic_intertwines (F : U →ₗ[K] U) (A : V →ₗ[K] V) (P : U →ₗ[K] V)
    (equivariance : ∀ x, P (F x)=A (P x)) (c d : K) (x : U) :
    P (quadratic F c d x) = quadratic A c d (P x) := by
  simp only [quadratic, map_add, map_smul, equivariance]

/-- A square quadratic relation on the full Frobenius descends to every
surjective equivariant quotient. -/
theorem descend_square (F : U →ₗ[K] U) (A : V →ₗ[K] V) (P : U →ₗ[K] V)
    (surj : Function.Surjective P) (equivariance : ∀ x, P (F x)=A (P x))
    (c d : K) (weil : ∀ x, quadratic F c d (quadratic F c d x)=0) (y : V) :
    quadratic A c d (quadratic A c d y)=0 := by
  obtain ⟨x,rfl⟩ := surj y
  have h := congrArg P (weil x)
  rw [quadratic_intertwines F A P equivariance, quadratic_intertwines F A P equivariance, map_zero] at h
  exact h

/-- An invertible two-dimensional quotient with the same determinant as
the quadratic factor has exactly that factor's trace, over the residue field. -/
theorem trace_from_square [Nontrivial V] (A : V →ₗ[K] V) (injective : Function.Injective A)
    (trace c det : K) (cayley : ∀ x, A (A x)+det • x = trace • A x)
    (nilpotent : ∀ x, quadratic A c det (quadratic A c det x)=0) :
    trace = -c := by
  have factor (x : V) : quadratic A c det x=(trace+c) • A x := by
    calc
      quadratic A c det x = (A (A x)+det • x)+c • A x := by unfold quadratic; abel
      _ = (trace+c) • A x := by rw [cayley, add_smul]
  by_contra h
  have nonzero : trace+c≠0 := by
    intro van
    apply h
    linear_combination van
  have kernel (x : V) (hz : quadratic A c det x=0) : x=0 := by
    have ax : A x=0 := (smul_eq_zero.mp ((factor x).symm.trans hz)).resolve_left nonzero
    exact injective (ax.trans A.map_zero.symm)
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  exact hx (kernel x (kernel _ (nilpotent x)))

def onPair (a b c d : K) : (K × K) →ₗ[K] (K × K) where
  toFun x := (a*x.1+b*x.2,c*x.1+d*x.2)
  map_add' x y := by
    apply Prod.ext <;> change _ = _ <;> simp <;> ring
  map_smul' t x := by
    apply Prod.ext <;> change _ = _ <;> simp <;> ring

theorem onPair_cayley (a b c d : K) (x : K×K) :
    onPair a b c d (onPair a b c d x)+(a*d-b*c) • x =
      (a+d) • onPair a b c d x := by
  apply Prod.ext <;> simp [onPair] <;> ring

theorem onPair_injective {a b c d : K} (det : a*d-b*c≠0) :
    Function.Injective (onPair a b c d) := by
  intro x y eq
  have first : a*x.1+b*x.2=a*y.1+b*y.2 := congrArg Prod.fst eq
  have second : c*x.1+d*x.2=c*y.1+d*y.2 := congrArg Prod.snd eq
  have left : (a*d-b*c)*(x.1-y.1)=0 := by linear_combination d*first-b*second
  have right : (a*d-b*c)*(x.2-y.2)=0 := by linear_combination a*second-c*first
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp left).resolve_left det))
    (sub_eq_zero.mp ((mul_eq_zero.mp right).resolve_left det))

/-- The square genus-two Weil polynomial determines the trace on a residual
two-coordinate quotient with determinant four. The coefficient is 1 in
the even-Y case and 0 in the even-X case. -/
theorem residual_trace (F : U →ₗ[K] U) (a b c d t : K)
    (P : U →ₗ[K] (K×K)) (surj : Function.Surjective P)
    (equivariance : ∀ x, P (F x)=onPair a b c d (P x))
    (det : a*d-b*c=4) (four : (4:K)≠0)
    (weil : ∀ x, quadratic F t 4 (quadratic F t 4 x)=0) : a+d= -t := by
  apply trace_from_square (onPair a b c d) (onPair_injective (det.trans_ne four)) (a+d) t 4
  · intro x
    simpa only [det] using (onPair_cayley a b c d x)
  · exact descend_square F (onPair a b c d) P surj equivariance t 4 weil

#print axioms quadratic_intertwines
#print axioms descend_square
#print axioms trace_from_square
#print axioms onPair_cayley
#print axioms onPair_injective
#print axioms residual_trace
end BealFiveThree.FrobeniusQuotient
