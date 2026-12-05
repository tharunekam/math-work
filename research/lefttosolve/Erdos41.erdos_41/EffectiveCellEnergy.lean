module
prelude
public import Init.Omega
public import Init.RCases
public import Init.Data.Int.Lemmas

@[expose] public section
namespace Erdos41.EffectiveCellEnergy

def sq (x : Int) := x*x

def total {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x::xs => f x+total f xs

private theorem nonneg_sq (x : Int) : 0≤sq x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem two_l (x : Int) : 2*x=x+x := by omega
private theorem two_r (x : Int) : x*2=x+x := by omega
private theorem three_l (x : Int) : 3*x=x+x+x := by omega
private theorem three_r (x : Int) : x*3=x+x+x := by omega

local macro "norm_poly" : tactic => `(tactic|
  (simp only [sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.neg_mul,Int.mul_neg,
    Int.mul_one,Int.one_mul,two_l,two_r,three_l,three_r]
   simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
   omega))

/-- Replacing the entries of one finite block by their exact mean gives
the squared-error difference of its fine and averaged energies. Integer
data suffice after clearing a common denominator. -/
theorem block_energy (xs : List Int) (u : Int)
    (mean : total id xs=(xs.length : Int)*u) :
    total (fun v => sq (v-u)) xs=total sq xs-(xs.length : Int)*sq u := by
  have expansion (ys : List Int) :
      total (fun v => sq (v-u)) ys=total sq ys-2*(u*total id ys)+(ys.length : Int)*sq u := by
    induction ys with
    | nil => simp [total]
    | cons v ys ih =>
      simp only [total,List.length_cons,Int.natCast_succ,id_eq] at ih ⊢
      rw [ih]
      norm_poly
  rw [expansion xs,mean]
  norm_poly

structure Site where
  coarse : Int
  fine : Int
  coarseShift : Int
  fineShift : Int

private theorem one_site (u v p q : Int) :
    sq v+sq q-3*(sq (v-u)+sq (u-p)+sq (p-q))≤2*(v*q) := by
  let x := v-u
  let y := u-p
  let z := p-q
  have id : 3*(sq x+sq y+sq z)-sq (v-q)=sq (x-y)+sq (y-z)+sq (z-x) := by
    unfold x y z
    norm_poly
  have n₁ := nonneg_sq (x-y)
  have n₂ := nonneg_sq (y-z)
  have n₃ := nonneg_sq (z-x)
  have identity : sq (v-q)=sq v+sq q-2*(v*q) := by norm_poly
  change 3*(sq (v-u)+sq (u-p)+sq (p-q))-sq (v-q)=_ at id
  omega

private theorem summed (xs : List Site) :
    total (fun r => sq r.fine) xs+total (fun r => sq r.fineShift) xs-
      3*(total (fun r => sq (r.fine-r.coarse)) xs+
         total (fun r => sq (r.coarse-r.coarseShift)) xs+
         total (fun r => sq (r.coarseShift-r.fineShift)) xs)
    ≤2*total (fun r => r.fine*r.fineShift) xs := by
  induction xs with
  | nil => decide
  | cons r xs ih =>
    have h := one_site r.coarse r.fine r.coarseShift r.fineShift
    simp only [total]
    omega

private theorem nonnegative (xs : List Site) (f : Site → Int) : 0≤total (fun r => sq (f r)) xs := by
  induction xs with
  | nil => simp [total]
  | cons x ys ih =>
    change 0≤sq (f x)+total (fun r => sq (f r)) ys
    exact Int.add_nonneg (nonneg_sq _) ih

/-- A small relative energy increment and a small coarse boundary
variation force positive autocorrelation of the actual fine histogram.
The shifted and unshifted statistics can be supplied by a reindexing of
the full zero-padded array. -/
theorem relative_autocorrelation (xs : List Site) (E : Int)
    (fine : E≤total (fun r => sq r.fine) xs)
    (shifted : E≤total (fun r => sq r.fineShift) xs)
    (error : 100*total (fun r => sq (r.fine-r.coarse)) xs≤E)
    (errorShift : 100*total (fun r => sq (r.coarseShift-r.fineShift)) xs≤E)
    (boundary : 10*total (fun r => sq (r.coarse-r.coarseShift)) xs≤E) :
    E≤2*total (fun r => r.fine*r.fineShift) xs := by
  have est := summed xs
  have good := nonnegative xs (fun r => r.fine-r.coarse)
  omega


end Erdos41.EffectiveCellEnergy
#print axioms Erdos41.EffectiveCellEnergy.block_energy
#print axioms Erdos41.EffectiveCellEnergy.relative_autocorrelation
