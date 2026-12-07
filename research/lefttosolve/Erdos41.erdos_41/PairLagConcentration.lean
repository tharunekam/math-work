module
prelude
public import Init.Data.Int.Order
public import Init.Omega
public import Init.RCases
public import Init.ByCases

@[expose] public section
namespace Erdos41.PairLagConcentration

def Two (x a b : Int) : Prop := x=a ∨ x=b
def DoubledMask (mask : Int → Prop) (z : Int) : Prop :=
  ∃ x y, mask x ∧ mask y ∧ x+y=z

private theorem endpoints {x y a b : Int} (hx : Two x a b) (hy : Two y a b)
    (different : x≠y) : x+y=a+b := by
  rcases hx with h|h <;> rcases hy with h'|h' <;> omega

/-- Two distinct allowed comparisons between two unordered pairs force a
pair sum into one of at most five translated doubled masks. -/
theorem two_contacts {mask : Int → Prop} {a b c d x y u v : Int}
    (xP : Two x a b) (uP : Two u a b) (yQ : Two y c d) (vQ : Two v c d)
    (different : x≠u ∨ y≠v) (first : mask (x-y)) (second : mask (u-v)) :
    DoubledMask mask ((a+b)-(c+d)) ∨
    (∃ z, Two z c d ∧ DoubledMask mask ((a+b)-2*z)) ∨
    (∃ z, Two z a b ∧ DoubledMask mask (2*z-(c+d))) := by
  by_cases xu : x=u
  · have yv := different.resolve_left (fun ne => ne xu)
    have pair := endpoints yQ vQ yv
    exact Or.inr (Or.inr ⟨x,xP,x-y,u-v,first,second,by omega⟩)
  by_cases yv : y=v
  · have pair := endpoints xP uP xu
    exact Or.inr (Or.inl ⟨y,yQ,x-y,u-v,first,second,by omega⟩)
  have p := endpoints xP uP xu
  have q := endpoints yQ vQ yv
  exact Or.inl ⟨x-y,u-v,first,second,by omega⟩

def Close (h x y : Int) : Prop := -h ≤ x-y ∧ x-y ≤ h

/-- Pairs incident to distant anchors can meet only if a total is close
to the anchor sum or the difference of totals is close to the anchor gap. -/
theorem anchored_contacts {h a b x u y v : Int} (nonneg : 0≤h)
    (apart : 3*h < b-a) (nearA : Close h x a) (nearB : Close h y b)
    (touch : Close h x y ∨ Close h x v ∨ Close h u y ∨ Close h u v) :
    Close (3*h) (x+u) (a+b) ∨ Close (3*h) (y+v) (a+b) ∨
      Close (3*h) ((x+u)-(y+v)) (a-b) := by
  unfold Close at *
  rcases touch with h' | h' | h' | h' <;> omega

end Erdos41.PairLagConcentration
