module
prelude
public import CorePhysicalProgressionGrid

public section

namespace E138Regularity.PhysicalProbeSampling

@[expose] def originalCyclicMul {p : Nat} (pp : 0<p) (u : Nat) (x : Fin p) : Fin p :=
  ⟨u*x.val%p,Nat.mod_lt _ pp⟩

theorem original_cyclic_mul_inverse {p : Nat} (pp : 0<p) (u v : Nat)
    (inverse : u*v%p=1) (x : Fin p) :
    originalCyclicMul pp u (originalCyclicMul pp v x)=x := by
  apply Fin.ext
  change u*(v*x.val%p)%p=x.val
  rw [Nat.mul_mod_mod,←Nat.mul_assoc,←Nat.mod_mul_mod (u*v) x.val p,inverse,Nat.one_mul,
    Nat.mod_eq_of_lt x.isLt]

/-- Multiplication by the unit stride may change with the horizontal
cell. Its actual inverse undoes the vertical placement only after
recovering the horizontal label. Both inverses hold for all points. -/
theorem core_variable_step_planar_bijection {H p : Nat} (P : CorePhysicalGrid H)
    (V : CorePhysicalGrid p) (pp : 0<p) (step inv : P.Cell → Nat)
    (inverse : ∀ c, step c*inv c%p=1) :
    let R := (c : P.Cell) × Fin (P.length c)
    let Z := (v : V.Cell) × Fin (V.length v)
    let put := fun z : R × Z => (P.put z.1,originalCyclicMul pp (step z.1.1) (V.put z.2))
    let get := fun x : Fin H × Fin p =>
      (P.get x.1,V.get (originalCyclicMul pp (inv (P.get x.1).1) x.2))
    (∀ z, get (put z)=z) ∧ ∀ x, put (get x)=x := by
  intro R Z put get
  constructor
  · rintro ⟨a,b⟩
    change (P.get (P.put a),V.get (originalCyclicMul pp (inv (P.get (P.put a)).1)
      (originalCyclicMul pp (step a.1) (V.put b))))=(a,b)
    rw [P.get_put,original_cyclic_mul_inverse pp (inv a.1) (step a.1)
      (by rw [Nat.mul_comm]; exact inverse a.1),V.get_put]
  · rintro ⟨x,y⟩
    change (P.put (P.get x),originalCyclicMul pp (step (P.get x).1)
      (V.put (V.get (originalCyclicMul pp (inv (P.get x).1) y))))=(x,y)
    rw [P.put_get,V.put_get,original_cyclic_mul_inverse pp _ _ (inverse _) y]

end E138Regularity.PhysicalProbeSampling
