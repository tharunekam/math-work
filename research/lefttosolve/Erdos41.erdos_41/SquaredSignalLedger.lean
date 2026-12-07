module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Data.List.Nat.Sum
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.SquaredSignalLedger

private theorem product (K a b x y : Nat) (hx : K*x^2≤a^2) (hy : K*y^2≤b^2) :
    K*(x*y)≤a*b := by
  have sq : (K*(x*y))^2≤(a*b)^2 := calc
    (K*(x*y))^2 = (K*x^2)*(K*y^2) := by grind
    _ ≤ a^2*b^2 := Nat.mul_le_mul hx hy
    _ = (a*b)^2 := by grind
  rcases Nat.lt_or_ge (a*b) (K*(x*y)) with bad|good
  · exact False.elim ((Nat.not_lt_of_ge sq) (Nat.pow_lt_pow_left bad (by decide)))
  · exact good

/-- A common squared lower factor survives summation without introducing
square roots or decreasing the factor. The row costs may already include
the multiplicity and edge-rank weight of each geometric offset. -/
theorem accumulate {ι : Type} (rows : List ι) (K : Nat) (f g : ι → Nat)
    (each : ∀i∈rows,K*(g i)^2≤(f i)^2) :
    K*((rows.map g).sum)^2≤((rows.map f).sum)^2 := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    let x := (rows.map g).sum
    let y := (rows.map f).sum
    have old : K*x^2≤y^2 := ih (fun i hi => each i (.tail _ hi))
    have head := each a (.head _)
    have cross := product K (f a) y (g a) x head old
    change K*(g a+x)^2≤(f a+y)^2
    calc
      _ = K*(g a)^2+2*(K*(g a*x))+K*x^2 := by grind
      _ ≤ (f a)^2+2*(f a*y)+y^2 :=
        Nat.add_le_add (Nat.add_le_add head (Nat.mul_le_mul_left _ cross)) old
      _ = _ := by grind

end Erdos41.SquaredSignalLedger
#print axioms Erdos41.SquaredSignalLedger.accumulate
