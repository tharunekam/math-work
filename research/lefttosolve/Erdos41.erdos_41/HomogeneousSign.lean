module
prelude
public import Init

@[expose] public section
namespace Erdos41.HomogeneousSign

/-- Homogeneous polynomial, ordered by increasing powers of X. -/
def value : List Int → Int → Int → Int
  | [], _, _ => 0
  | c::rest, x, y => c*y^rest.length + x*value rest x y

def plus : List Int → List Int → List Int
  | [], v => v
  | u, [] => u
  | a::u, b::v => (a+b)::plus u v

private theorem plus_len (u v : List Int) (h : u.length=v.length) :
    (plus u v).length=u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [plus]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v => simp only [List.length_cons,Nat.succ.injEq] at h
                  simp [plus,ih v h]

private theorem plus_val (u v : List Int) (h : u.length=v.length) (x y : Int) :
    value (plus u v) x y = value u x y+value v x y := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [plus,value]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [plus,value,plus_len u v h,ih v h,←h,Int.add_mul,Int.mul_add]
      ac_rfl

private theorem pad (u : List Int) (x y : Int) :
    value (u++[0]) x y=y*value u x y := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    simp only [List.cons_append,value,List.length_append,List.length_cons,List.length_nil,
      Nat.zero_add,Nat.add_zero,Int.pow_succ,ih,Int.mul_add]
    ac_rfl

private theorem scale (u : List Int) (c x y : Int) :
    value (u.map (fun a => c*a)) x y=c*value u x y := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    simp only [List.map_cons,value,List.length_map,ih,Int.mul_add]
    ac_rfl

def bin : Nat → List Int
  | 0 => [1]
  | n+1 => plus (bin n++[0]) (0::bin n)

private theorem bin_len (n : Nat) : (bin n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bin]
    rw [plus_len]
    · simp [ih]
    · simp

private theorem bin_val (n : Nat) (x y : Int) : value (bin n) x y=(x+y)^n := by
  induction n with
  | zero => simp [bin,value]
  | succ n ih =>
    simp only [bin]
    rw [plus_val _ _ (by simp),pad]
    simp only [value,Int.zero_mul,Int.zero_add,ih,Int.pow_succ,Int.mul_add]
    ac_rfl

/-- Expand the second coordinate X+Y into X and Y. -/
def transform : List Int → List Int
  | [] => []
  | c::u => plus ((bin u.length).map (fun a => c*a)) (0::transform u)

private theorem transform_len (u : List Int) : (transform u).length=u.length := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    simp only [transform]
    rw [plus_len]
    · simp [bin_len]
    · simp [bin_len,ih]

theorem identity (u : List Int) (x y : Int) :
    value (transform u) x y=value u x (x+y) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    simp only [transform]
    rw [plus_val _ _ (by simp [bin_len,transform_len]),scale,bin_val]
    simp [value,ih]

private theorem nonnegative (u : List Int) (x y : Int) (hx : 0≤x) (hy : 0≤y)
    (coeff : ∀a∈u,0≤a) : 0≤value u x y := by
  induction u with
  | nil => exact Int.le_refl _
  | cons a u ih =>
    exact Int.add_nonneg (Int.mul_nonneg (coeff a (.head _)) (Int.pow_nonneg hy))
      (Int.mul_nonneg hx (ih (fun b hb => coeff b (.tail _ hb))))

/-- An entirely integer proof of nonnegativity on the whole rational
unit interval after homogeneous denominators have been cleared. -/
theorem certifies (u : List Int) (coeff : ∀a∈transform u,0≤a)
    (x y : Int) (hx : 0≤x) (hy : 0≤y) : 0≤value u x (x+y) :=
  identity u x y ▸ nonnegative (transform u) x y hx hy coeff

end Erdos41.HomogeneousSign
#print axioms Erdos41.HomogeneousSign.identity
#print axioms Erdos41.HomogeneousSign.certifies
