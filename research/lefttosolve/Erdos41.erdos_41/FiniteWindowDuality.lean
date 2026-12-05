module

prelude
public import PrimitiveQuarticMass

@[expose] public section
namespace Erdos41.FiniteWindowDuality
open IntegerHistogram PrimitiveQuarticMass

theorem total_right {α : Type} (rows : List α) (f : α → Int) (c : Int) :
    total (fun r => f r*c) rows = total f rows*c := by
  induction rows with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,ih]
    grind

theorem total_left {α : Type} (rows : List α) (f : α → Int) (c : Int) :
    total (fun r => c*f r) rows = c*total f rows := by
  simpa only [Int.mul_comm c] using total_right rows f c

private theorem residual {α : Type} (rows : List α) (f g : α → Int) (a b : Int) :
    0 ≤ a^2*total (fun r => (g r)^2) rows + b^2*total (fun r => (f r)^2) rows -
      2*a*b*total (fun r => f r*g r) rows := by
  induction rows with
  | nil => simp [total]
  | cons r rs ih =>
    simp only [total]
    have expand (p q u v e h c : Int) :
        p^2*(v^2+e)+q^2*(u^2+h)-2*p*q*(u*v+c) =
          (p^2*e+q^2*h-2*p*q*c)+(p*v-q*u)^2 := by grind
    rw [expand]
    exact Int.add_nonneg ih (Int.sq_nonneg _)

/-- Finite two-function Cauchy-Schwarz, with arbitrary signed integer input. -/
theorem cauchy {α : Type} (rows : List α) (f g : α → Int) :
    (total (fun r => f r*g r) rows)^2 ≤
      total (fun r => (f r)^2) rows * total (fun r => (g r)^2) rows := by
  induction rows with
  | nil => simp [total]
  | cons r rs ih =>
    have h := residual rs f g (f r) (g r)
    have expand (a b u v c : Int) :
        (a^2+u)*(b^2+v)-(a*b+c)^2 =
        (u*v-c^2)+(a^2*v+b^2*u-2*a*b*c) := by grind
    have positive : 0≤((f r)^2+total (fun r => (f r)^2) rs)*
        ((g r)^2+total (fun r => (g r)^2) rs) -
        (f r*g r+total (fun r => f r*g r) rs)^2 := by
      rw [expand]
      exact Int.add_nonneg (by omega) h
    simp only [total]
    omega

def band (width : Nat) (value center : Int) : Bool :=
  decide (center≤value ∧ value<center+width)

def mass {α : Type} (entries : List α) (value weight : α → Int)
    (width : Nat) (t : Int) : Int :=
  total (fun e => if band width (value e) t then weight e else 0) entries

/-- The smoothing/test pairing may be summed by entries or by physical centers. -/
theorem exchanged {α : Type} (entries : List α) (value weight : α → Int)
    (width : Nat) (centers : List Int) (g : Int → Int) :
    total (fun t => mass entries value weight width t*g t) centers =
    total (fun e => weight e * total (fun t =>
      if band width (value e) t then g t else 0) centers) entries := by
  calc
    _ = total (fun t => total (fun e =>
        (if band width (value e) t then weight e else 0)*g t) entries) centers := by
      apply congrArg (fun f => total f centers)
      funext t
      exact (total_right entries _ (g t)).symm
    _ = total (fun e => total (fun t =>
        (if band width (value e) t then weight e else 0)*g t) centers) entries :=
      total_flip centers entries _
    _ = _ := by
      apply congrArg (fun f => total f entries)
      funext e
      rw [←total_left]
      apply congrArg (fun f => total f centers)
      funext t
      cases h : band width (value e) t <;> simp [h]

/-- The complete dual estimate after supplying nonnegative weights and a
per-entry count of the retained one-sided test values. -/
theorem certified_test {α : Type} (entries : List α) (value weight : α → Int)
    (width : Nat) (centers : List Int) (g : Int → Int) (target : α → Int)
    (wpos : ∀e∈entries,0≤weight e)
    (lower : ∀ e∈entries, target e≤total (fun t =>
      if band width (value e) t then g t else 0) centers)
    (positive : 0≤total (fun e => weight e*target e) entries) :
    (total (fun e => weight e*target e) entries)^2 ≤
      total (fun t => (mass entries value weight width t)^2) centers *
      total (fun t => (g t)^2) centers := by
  have low : total (fun e => weight e*target e) entries ≤
      total (fun t => mass entries value weight width t*g t) centers := by
    rw [exchanged]
    apply total_mono
    intro e he
    exact Int.mul_le_mul_of_nonneg_left (lower e he) (wpos e he)
  have high := cauchy centers (mass entries value weight width) g
  have sq (a b : Int) (ha : 0≤a) (hab : a≤b) : a^2≤b^2 := by
    have h := Int.mul_nonneg (show 0≤b-a by omega) (show 0≤b+a by omega)
    have identity : (b-a)*(b+a)=b^2-a^2 := by grind
    rw [identity] at h
    omega
  exact Int.le_trans (sq _ _ positive low) high

end Erdos41.FiniteWindowDuality
#print axioms Erdos41.FiniteWindowDuality.cauchy
#print axioms Erdos41.FiniteWindowDuality.exchanged
#print axioms Erdos41.FiniteWindowDuality.certified_test
