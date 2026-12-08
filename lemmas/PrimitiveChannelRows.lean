import lemmas.PrimitiveChainEdge
import lemmas.PrimitiveFermat
import lemmas.PrimitiveSelectorChain

namespace PrimitiveSelector

/-- The CRT condition associated with one channel step, recording its actual
valuation witness and the matching local target. -/
structure ChannelStep (p q R c shift : Nat) : Prop where
  parent_pos : 0 < p
  child_prime : PrimeByDivisors q
  child_mod_four : q % 4 = 3
  units : q.Coprime (4*25)
  local_target : ∃ k u : Nat, q.Coprime u ∧ 25^p = 1 + q^(2*k+1)*u ∧
    (25^shift * R) % q^(2*k+2) = 4^c % q^(2*k+2)

/-- If the shifted exponent is divisible by the parent prime then it is
divisible by the child prime as well. -/
theorem ChannelStep.force {p q R c shift d x y : Nat} (row : ChannelStep p q R c shift)
    (hr : R = 4^c*25^d + x^2 + y^2) (parent : p ∣ d+shift) : q ∣ d+shift := by
  obtain ⟨k,u,unit,base,target⟩ := row.local_target
  have pair := shiftedExponentEdge row.child_prime.1 row.parent_pos row.units
    (primeBinaryNormCoordinates row.child_prime row.child_mod_four)
    unit (congrArg (fun a : Nat => a % q^(2*k+2)) base) target hr parent
  exact Nat.dvd_trans (Nat.dvd_mul_left q p) pair

/-- Local CRT conditions in path order. -/
def ChannelRows (R c shift : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | p, q::qs => ChannelStep p q R c shift ∧ ChannelRows R c shift q qs

theorem ChannelRows.force {p R c shift d x y : Nat} {qs : List Nat}
    (rows : ChannelRows R c shift p qs) (hr : R = 4^c*25^d+x^2+y^2) :
    Sun.PrimitiveSelector.edgesForce p qs (d+shift) := by
  induction qs generalizing p with
  | nil => trivial
  | cons q qs ih => exact ⟨rows.1.force hr, ih rows.2⟩

/-- The congruences for two finite paths and their sizes exclude every
choice of both exponents and both free coordinates at this R. -/
theorem excludes_of_channel_rows {R B : Nat} {qs₀ qs₁ : List Nat}
    (h8 : R%8=6) (h9 : R%9=1) (bound : R < 25^B)
    (len₀ : B+3 ≤ Sun.PrimitiveSelector.chainLcm 3 qs₀)
    (len₁ : B+2 ≤ Sun.PrimitiveSelector.chainLcm 3 qs₁)
    (rows₀ : ChannelRows R 0 3 3 qs₀) (rows₁ : ChannelRows R 1 2 3 qs₁) :
    ∀ c d u v : Nat, R ≠ 4^c*25^d+u^2+v^2 := by
  apply Sun.PrimitiveSelector.excludes_first_root_one h8 h9 bound len₀ len₁
  · intro d u v hr
    exact rows₀.force (by simpa using hr)
  · intro d u v hr
    exact rows₁.force (by simpa using hr)

#print axioms ChannelStep.force
#print axioms excludes_of_channel_rows

end PrimitiveSelector
