module
prelude
public import Init.Classical
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Data.Nat.MinMax
public import Init.Data.Int.Pow
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.List.TakeDrop
public import Init.Omega

@[expose] public section
namespace Erdos41.DyadicHoleHistogram

def total : List Int → Int | [] => 0 | x::xs => x+total xs

def squares : List Int → Int | [] => 0 | x::xs => x^2+squares xs

def error (L p : Int) : List Int → Int
  | [] => 0
  | x::xs => (L*x-p)^2+error L p xs

def dot : List Int → List Int → Int
  | x::xs,y::ys => x*y+dot xs ys
  | _,_ => 0

private theorem err_nonnegative (L p : Int) (xs : List Int) : 0≤error L p xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => have h := Int.sq_nonneg (L*x-p); simp only [error]; omega

theorem variance (L p : Int) (xs : List Int) :
    error L p xs=L^2*squares xs-2*L*p*total xs+(xs.length:Int)*p^2 := by
  induction xs with
  | nil => simp [error,squares,total]
  | cons x xs ih =>
    simp only [error,squares,total,List.length_cons,Int.natCast_add,Int.natCast_one,ih]
    grind

private theorem err_drop (L p : Int) (s : Nat) (xs : List Int) :
    error L p (xs.drop s)≤error L p xs := by
  induction s generalizing xs with
  | zero => simp
  | succ s ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have h := ih xs
      have e := Int.sq_nonneg (L*x-p)
      simp only [List.drop_succ_cons,error]; omega

private theorem pair (L p : Int) (xs ys : List Int) :
    ((min xs.length ys.length : Nat) : Int)*p^2≤2*L^2*dot xs ys+error L p xs+error L p ys := by
  induction xs generalizing ys with
  | nil =>
    have h := err_nonnegative L p ys
    simpa only [List.length_nil,Nat.zero_min,Int.natCast_zero,Int.zero_mul,dot,error,Int.mul_zero,Int.zero_add] using h
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h := err_nonnegative L p (x::xs)
      simpa only [List.length_nil,Nat.min_zero,Int.natCast_zero,Int.zero_mul,dot,Int.mul_zero,error,Int.zero_add,Int.add_zero] using h
    | cons y ys =>
      have rest := ih ys
      have point : p^2≤2*L^2*(x*y)+(L*x-p)^2+(L*y-p)^2 := by
        have nn := Int.sq_nonneg (L*x+L*y-p)
        have e : 2*L^2*(x*y)+(L*x-p)^2+(L*y-p)^2=p^2+(L*x+L*y-p)^2 := by grind
        rw [e]; omega
      simp only [List.length_cons,Nat.succ_min_succ,Int.natCast_succ,dot,error,Int.add_mul,Int.one_mul,Int.mul_add]
      omega

/-- Within a single coarse bin, pair only entries exactly s fine bins
apart. At most two squared errors are charged to any one entry. -/
theorem one_bin (xs : List Int) (L s : Nat) (len : xs.length=L) (bound : s≤L) :
    ((L:Int)-s)*(total xs)^2 ≤ 2*(L:Int)^2*dot xs (xs.drop s)+
      2*(L:Int)*((L:Int)*squares xs-(total xs)^2) := by
  have h := pair (L:Int) (total xs) xs (xs.drop s)
  have ed := err_drop (L:Int) (total xs) s xs
  have le : (xs.drop s).length≤xs.length := by simp
  rw [Nat.min_eq_right le,List.length_drop,len] at h
  have cast : ((L-s:Nat):Int)=(L:Int)-s := by omega
  rw [cast] at h
  have eq : error (L:Int) (total xs) xs=(L:Int)*((L:Int)*squares xs-(total xs)^2) := by
    rw [variance,len]; grind
  calc
    _ ≤ 2*(L:Int)^2*dot xs (xs.drop s)+error (L:Int) (total xs) xs+
          error (L:Int) (total xs) (xs.drop s) := h
    _ ≤ 2*(L:Int)^2*dot xs (xs.drop s)+error (L:Int) (total xs) xs+
          error (L:Int) (total xs) xs := by omega
    _ = _ := by rw [eq]; grind

def coarse : List (List Int) → Int
  | [] => 0
  | xs::rest => (total xs)^2+coarse rest

def fine : List (List Int) → Int
  | [] => 0
  | xs::rest => squares xs+fine rest

def lag (s : Nat) : List (List Int) → Int
  | [] => 0
  | xs::rest => dot xs (xs.drop s)+lag s rest

theorem ledger (rows : List (List Int)) (L s : Nat)
    (width : ∀xs∈rows,xs.length=L) (bound : s≤L) :
    ((L:Int)-s)*coarse rows≤2*(L:Int)^2*lag s rows+
      2*(L:Int)*((L:Int)*fine rows-coarse rows) := by
  induction rows with
  | nil => simp [coarse,fine,lag]
  | cons xs rs ih =>
    have head := one_bin xs L s (width xs (by simp)) bound
    have tail := ih (fun t ht => width t (by simp [ht]))
    simp only [coarse,fine,lag,Int.mul_add,Int.mul_sub] at head tail ⊢
    omega

private theorem coarse_nonnegative (rows : List (List Int)) : 0≤coarse rows := by
  induction rows with
  | nil => exact Int.le_refl _
  | cons xs rs ih => have h := Int.sq_nonneg (total xs); simp only [coarse]; omega

/-- The exact finite-scale transfer of a small orthogonal histogram
increment to every prescribed short lag, simultaneously in all bins. -/
theorem small_increment (rows : List (List Int)) (L s : Nat)
    (width : ∀xs∈rows,xs.length=L) (positive : 0<L) (shift : 4*s≤L)
    (gain : 8*((L:Int)*fine rows-coarse rows)≤coarse rows) :
    coarse rows≤4*(L:Int)*lag s rows := by
  have raw := ledger rows L s width (by omega)
  have c := coarse_nonnegative rows
  have ls : 4*(s:Int)≤(L:Int) := by omega
  have a := Int.mul_le_mul_of_nonneg_right ls c
  have b := Int.mul_le_mul_of_nonneg_left gain (show 0≤(L:Int) by omega)
  apply Classical.byContradiction
  intro neg
  have reversed : 4*(L:Int)*lag s rows < coarse rows := by omega
  have contrad := Int.mul_lt_mul_of_pos_right reversed (show 0<(L:Int) by omega)
  have ea : 4*(s:Int)*coarse rows=4*((s:Int)*coarse rows) := by grind
  have eb : (L:Int)*(8*((L:Int)*fine rows-coarse rows))=
      8*((L:Int)*((L:Int)*fine rows-coarse rows)) := by grind
  have er : 2*(L:Int)^2*lag s rows=2*((L:Int)^2*lag s rows) := by grind
  have er' : 2*(L:Int)*((L:Int)*fine rows-coarse rows)=2*((L:Int)*((L:Int)*fine rows-coarse rows)) := by grind
  have et : 4*(L:Int)*lag s rows*(L:Int)=4*((L:Int)^2*lag s rows) := by grind
  rw [ea] at a; rw [eb] at b; rw [Int.sub_mul,er,er'] at raw; rw [et,Int.mul_comm (coarse rows)] at contrad
  omega

end Erdos41.DyadicHoleHistogram
#print axioms Erdos41.DyadicHoleHistogram.variance
#print axioms Erdos41.DyadicHoleHistogram.ledger
#print axioms Erdos41.DyadicHoleHistogram.small_increment
