module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Data.List.Nat.Sum
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.ScaledSquareLedger

private theorem product (K L a b x y : Nat)
    (hx : K*x^2≤L*a^2) (hy : K*y^2≤L*b^2) : K*(x*y)≤L*(a*b) := by
  have sq : (K*(x*y))^2≤(L*(a*b))^2 := calc
    _ = (K*x^2)*(K*y^2) := by grind
    _ ≤ (L*a^2)*(L*b^2) := Nat.mul_le_mul hx hy
    _ = _ := by grind
  rcases Nat.lt_or_ge (L*(a*b)) (K*(x*y)) with bad|good
  · exact False.elim ((Nat.not_lt_of_ge sq) (Nat.pow_lt_pow_left bad (by decide)))
  · exact good

/-- Integer square comparisons with a shared rational factor survive addition. -/
theorem accumulate {ι : Type} (rows : List ι) (K L : Nat) (x y : ι → Nat)
    (each : ∀i∈rows,K*(x i)^2≤L*(y i)^2) :
    K*((rows.map x).sum)^2≤L*((rows.map y).sum)^2 := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    let u := (rows.map x).sum
    let v := (rows.map y).sum
    have old : K*u^2≤L*v^2 := ih (fun i hi => each i (.tail _ hi))
    have head := each a (.head _)
    have cross := product K L (y a) v (x a) u head old
    change K*(x a+u)^2≤L*(y a+v)^2
    calc
      _ = K*(x a)^2+2*(K*(x a*u))+K*u^2 := by grind
      _ ≤ L*(y a)^2+2*(L*(y a*v))+L*v^2 :=
        Nat.add_le_add (Nat.add_le_add head (Nat.mul_le_mul_left _ cross)) old
      _ = _ := by grind

end Erdos41.ScaledSquareLedger
#print axioms Erdos41.ScaledSquareLedger.accumulate
