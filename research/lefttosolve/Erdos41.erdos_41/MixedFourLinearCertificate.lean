module
prelude
public import Init.Data.List.Lemmas
public import Init.Data.Int.Lemmas
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.MixedFourLinearCertificate

abbrev Row := List Int

def evaluate (values : Nat → Int) (start : Nat) : Row → Int
  | [] => 0
  | x::xs => x * values start + evaluate values (start+1) xs

def plus : Row → Row → Row
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::plus xs ys

def scale (c : Int) (xs : Row) : Row := xs.map (fun x => c*x)

def combine : List Int → List Row → Row
  | c::cs,r::rs => plus (scale c r) (combine cs rs)
  | _,_ => []

theorem evaluate_plus (values : Nat → Int) (s : Nat) (xs ys : Row) :
    evaluate values s (plus xs ys)=evaluate values s xs+evaluate values s ys := by
  induction xs generalizing s ys with
  | nil => simp [plus,evaluate]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus,evaluate]
    | cons y ys =>
      simp only [plus,evaluate,ih,Int.add_mul]
      omega

theorem evaluate_scale (values : Nat → Int) (s : Nat) (c : Int) (xs : Row) :
    evaluate values s (scale c xs)=c*evaluate values s xs := by
  induction xs generalizing s with
  | nil => simp [scale,evaluate]
  | cons x xs ih =>
    change (c*x)*values s+evaluate values (s+1) (scale c xs)=c*(x*values s+evaluate values (s+1) xs)
    rw [ih,Int.mul_add,Int.mul_assoc]

theorem kills_combination (values : Nat → Int) (s : Nat) (weights : List Int)
    (rows : List Row) (killed : ∀ r∈rows,evaluate values s r=0) :
    evaluate values s (combine weights rows)=0 := by
  induction weights generalizing rows with
  | nil => simp [combine,evaluate]
  | cons c cs ih =>
    cases rows with
    | nil => simp [combine,evaluate]
    | cons r rs =>
      have head := killed r (.head _)
      have tail := ih rs (fun t ht => killed t (.tail _ ht))
      simp only [combine,evaluate_plus,evaluate_scale,head,tail,Int.mul_zero,Int.add_zero]

theorem follows (values : Nat → Int) (s : Nat) (rows : List Row)
    (killed : ∀ r∈rows,evaluate values s r=0) (weights : List Int) (d : Int)
    (target : Row) (nz : d≠0) (certificate : combine weights rows=scale d target) :
    evaluate values s target=0 := by
  have h := kills_combination values s weights rows killed
  rw [certificate,evaluate_scale] at h
  exact (Int.mul_eq_zero.mp h).resolve_left nz

end Erdos41.MixedFourLinearCertificate
#print axioms Erdos41.MixedFourLinearCertificate.follows
