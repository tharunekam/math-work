prelude
import RamseyTripleEnergy
import RamseyErrorCounting

namespace Erdos77SignedPairs

open Erdos77TripleEnergy

def squareSum (n : Nat) (f : Nat → Nat → Int) : Int := total n (fun i => total n (f i))

def triangle (n : Nat) (f : Nat → Nat → Int) : Int := total n (fun i => total i (f i))

theorem square_congr {n : Nat} {f g : Nat → Nat → Int}
    (h : ∀ i, i<n → ∀ j, j<n → f i j=g i j) : squareSum n f=squareSum n g :=
  total_congr (fun i hi => total_congr (h i hi))

theorem square_add (n : Nat) (f g : Nat → Nat → Int) :
    squareSum n (fun i j => f i j+g i j)=squareSum n f+squareSum n g := by
  unfold squareSum
  rw [← total_add]
  exact total_congr (fun i _ => total_add n _ _)

theorem square_scale (n : Nat) (c : Int) (f : Nat → Nat → Int) :
    squareSum n (fun i j => c*f i j)=c*squareSum n f := by
  unfold squareSum
  rw [← total_scale]
  exact total_congr (fun i _ => total_scale n c _)

theorem square_const_rows {n : Nat} (a : Nat → Nat → Int) (b : Nat → Int)
    (rows : ∀ i, i<n → total n (a i)=0) : squareSum n (fun i j => b i*a i j)=0 := by
  calc
    _ = total n (fun _ => (0:Int)) := by
      apply total_congr
      intro i hi
      rw [total_scale,rows i hi,Int.mul_zero]
    _ = 0 := by rw [total_constant,Int.mul_zero]

theorem square_eq_twice_triangle (n : Nat) (f : Nat → Nat → Int)
    (s : ∀ i j,f i j=f j i) (d : ∀ i,f i i=0) : squareSum n f=2*triangle n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have row : total n (fun i => f i n)=total n (f n) := total_congr (fun i _ => s i n)
    change total n (fun i => total n (f i)+f i n)+(total n (f n)+f n n)=
      2*(triangle n f+total n (f n))
    rw [total_add,row,d]
    change squareSum n f+total n (f n)+(total n (f n)+0)=_
    rw [ih]
    omega

theorem triangle_congr {n : Nat} {f g : Nat → Nat → Int}
    (h : ∀ i, i<n → ∀ j, j<i → f i j=g i j) : triangle n f=triangle n g :=
  total_congr (fun i hi => total_congr (h i hi))

theorem triangle_sub (n : Nat) (f g : Nat → Nat → Int) :
    triangle n (fun i j => f i j-g i j)=triangle n f-triangle n g := by
  have tsum (m : Nat) (u v : Nat → Int) : total m (fun i => u i-v i)=total m u-total m v := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [total,ih]; omega
  unfold triangle
  rw [← tsum]
  exact total_congr (fun i _ => tsum i _ _)

def vertices : Nat → List Nat
  | 0 => []
  | n+1 => n::vertices n

def flag (b : Bool) : Int := if b then 1 else 0

private theorem total_flag (n : Nat) (f : Nat → Bool) :
    total n (fun i => flag (f i)) = (((vertices n).filter f).length : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : f n <;> simp [vertices,total,flag,h] at ih ⊢ <;> omega

theorem triangle_edges (n : Nat) (E : Nat → Nat → Bool) :
    triangle n (fun i j => flag (E i j)) = (Erdos77GreedyIndependence.edges E (vertices n) : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change triangle n _ + total n (fun i => flag (E n i)) =
      ((Erdos77GreedyIndependence.degree E (vertices n) n + Erdos77GreedyIndependence.edges E (vertices n):Nat):Int)
    rw [ih,total_flag,Int.natCast_add]
    exact Int.add_comm _ _

end Erdos77SignedPairs

#print axioms Erdos77SignedPairs.square_eq_twice_triangle
#print axioms Erdos77SignedPairs.square_const_rows
#print axioms Erdos77SignedPairs.triangle_edges
