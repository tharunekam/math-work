module
prelude
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section
namespace Erdos41.PaletteProductTest

/-- The palette has a+1 classes inside a modulus of a+b+1 classes.
The hit marks equality of the sampled pair in this coordinate. -/
structure Axis (α : Type) where
  a : Nat
  b : Nat
  hit : α → Bool

def Axis.support (c : Axis α) : Nat := c.a+1
def Axis.factor (c : Axis α) : Nat := c.support*c.a+c.b

def supports : List (Axis α) → Nat
  | [] => 1
  | c::cs => c.support*supports cs

def factors : List (Axis α) → Nat
  | [] => 1
  | c::cs => c.factor*factors cs

def score : List (Axis α) → List α → Nat
  | [],xs => xs.length
  | c::cs,xs => c.a*score cs xs+c.b*score cs (xs.filter c.hit)

/-- Each coordinate intersection retains the global pair mass divided by
the product of its permitted palette sizes. -/
def Faces : List (Axis α) → List α → Nat → Nat → Prop
  | [],xs,m,t => m ≤ t*xs.length
  | c::cs,xs,m,t => Faces cs xs m t ∧ Faces cs (xs.filter c.hit) m (t*c.support)

/-- Positive tensorization of arbitrary palette correlations, with integer
coefficients and no independence assumption on the sampled sites. -/
theorem lower (cs : List (Axis α)) (xs : List α) (m t : Nat)
    (faces : Faces cs xs m t) :
    m*factors cs ≤ t*supports cs*score cs xs := by
  induction cs generalizing xs t with
  | nil => simpa only [Faces,factors,supports,score,Nat.mul_one] using faces
  | cons c cs ih =>
    obtain ⟨left,right⟩ := faces
    have first := Nat.mul_le_mul_left (c.support*c.a) (ih xs t left)
    have second := Nat.mul_le_mul_left c.b (ih (xs.filter c.hit) (t*c.support) right)
    have both := Nat.add_le_add first second
    simpa only [factors,supports,score,Axis.factor,Nat.mul_add,Nat.add_mul,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using both

def weight : List (Axis α) → α → Nat
  | [],_ => 1
  | c::cs,x => (c.a + if c.hit x then c.b else 0)*weight cs x

private theorem score_nil (cs : List (Axis α)) : score cs [] = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [score,ih]

private theorem score_cons (cs : List (Axis α)) (x : α) (xs : List α) :
    score cs (x::xs) = weight cs x + score cs xs := by
  induction cs generalizing xs with
  | nil => simp [score,weight,Nat.add_comm]
  | cons c cs ih =>
    cases hit : c.hit x <;>
      simp [score,weight,List.filter,hit,ih,Nat.mul_add,Nat.add_mul,
        Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem score_eq_sum (cs : List (Axis α)) (xs : List α) :
    score cs xs = (xs.map (weight cs)).sum := by
  induction xs with
  | nil => exact score_nil cs
  | cons x xs ih => simp only [score_cons,List.map_cons,List.sum_cons,ih]

/-- Exact squared norm of the one-coordinate test on its complete set of
residues. One hit has weight a+b and the other a+b cells have weight a. -/
theorem coordinate_norm (c : Axis α) :
    (c.a+c.b)*(c.a+c.b)+(c.a+c.b)*(c.a*c.a)=(c.a+c.b)*c.factor := by
  rw [←Nat.mul_add]
  have inner : c.a+c.b+c.a*c.a = c.factor := by
    unfold Axis.factor Axis.support
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [inner]

end Erdos41.PaletteProductTest
#print axioms Erdos41.PaletteProductTest.lower
#print axioms Erdos41.PaletteProductTest.score_eq_sum
#print axioms Erdos41.PaletteProductTest.coordinate_norm
