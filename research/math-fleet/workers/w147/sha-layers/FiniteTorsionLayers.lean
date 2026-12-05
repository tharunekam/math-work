module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Set.Finite.Lattice

public section

namespace BSDResearch

variable {A : Type*} [AddCommGroup A]

/-- Multiplication by n sends the (m*n)-kernel to the m-kernel.
Subtracting one chosen point of a nonempty fibre embeds that fibre in the n-kernel. -/
theorem finite_killed_mul (m n : ℕ)
    (hm : {x : A | m • x = 0}.Finite) (hn : {x : A | n • x = 0}.Finite) :
    {x : A | (m * n) • x = 0}.Finite := by
  apply Set.Finite.of_finite_fibers (fun x : A => n • x)
  · apply hm.subset
    rintro _ ⟨x, hx, rfl⟩
    change m • (n • x) = 0
    rw [← mul_nsmul']
    exact hx
  · rintro _ ⟨a, ha, rfl⟩
    apply hn.of_injOn (f := fun x : A => x - a)
    · intro x hx
      have he : n • x = n • a := hx.2
      change n • (x - a) = 0
      rw [nsmul_sub, he, sub_self]
    · intro x _ y _ he
      exact sub_left_inj.mp he

/-- A finite kernel at a single integer gives finite kernels at all of its powers. -/
theorem finite_killed_pow (p : ℕ) (hp : {x : A | p • x = 0}.Finite) (k : ℕ) :
    {x : A | p ^ k • x = 0}.Finite := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply (Set.finite_singleton (0 : A)).subset
    intro x hx
    exact (one_nsmul x).symm.trans hx
  | succ k ih =>
    rw [pow_succ]
    exact finite_killed_mul (p ^ k) p ih hp

end BSDResearch

#print axioms BSDResearch.finite_killed_mul
#print axioms BSDResearch.finite_killed_pow
