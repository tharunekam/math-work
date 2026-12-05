import Init

/-! Integer path-product bounds for the small squarefree odd-support exclusions
in the unitary-perfect supplier forest. Entries in a path are its prime
vertices minus one. Ratios are the reciprocals of the path weights. -/

namespace SquarefreeSupplierCaps

structure Ratio where
  num : Nat
  den : Nat
  pos : 0 < den

def prod (r s : Ratio) : Ratio :=
  ⟨r.num*s.num,r.den*s.den,Nat.mul_pos r.pos s.pos⟩

def Lower (a b : Nat) (r : Ratio) : Prop := a*r.den ≤ b*r.num
def Upper (a b : Nat) (r : Ratio) : Prop := b*r.num ≤ a*r.den

private theorem lower_prod {a b c d : Nat} {r s : Ratio}
    (hr : Lower a b r) (hs : Lower c d s) : Lower (a*c) (b*d) (prod r s) := by
  change a*r.den ≤ b*r.num at hr
  change c*s.den ≤ d*s.num at hs
  change (a*c)*(r.den*s.den) ≤ (b*d)*(r.num*s.num)
  calc
    _ = (a*r.den)*(c*s.den) := by ac_rfl
    _ ≤ (b*r.num)*(d*s.num) := Nat.mul_le_mul hr hs
    _ = _ := by ac_rfl

private theorem weaken {a b c d : Nat} {r : Ratio} (hb : 0 < b)
    (bound : Lower a b r) (cmp : c*b ≤ d*a) : Lower c d r := by
  change a*r.den ≤ b*r.num at bound
  change c*r.den ≤ d*r.num
  apply Nat.le_of_mul_le_mul_left (c:=b) ?_ hb
  calc
    _ = (c*b)*r.den := by ac_rfl
    _ ≤ (d*a)*r.den := Nat.mul_le_mul_right _ cmp
    _ = d*(a*r.den) := by ac_rfl
    _ ≤ d*(b*r.num) := Nat.mul_le_mul_left _ bound
    _ = _ := by ac_rfl

private theorem contradiction_of_caps {a b c d : Nat} {r : Ratio}
    (lo : Lower a b r) (hi : Upper c d r) (gap : b*c < a*d) : False := by
  change a*r.den ≤ b*r.num at lo
  change d*r.num ≤ c*r.den at hi
  have bad : (a*d)*r.den ≤ (b*c)*r.den := calc
    _ = d*(a*r.den) := by ac_rfl
    _ ≤ d*(b*r.num) := Nat.mul_le_mul_left _ lo
    _ = b*(d*r.num) := by ac_rfl
    _ ≤ b*(c*r.den) := Nat.mul_le_mul_left _ hi
    _ = _ := by ac_rfl
  exact (Nat.not_lt_of_ge bad) (Nat.mul_lt_mul_of_pos_right gap r.pos)

def numer : List Nat → Nat
  | [] => 1
  | x::xs => (x+1)*numer xs

def denom : List Nat → Nat
  | [] => 1
  | x::xs => (x+2)*denom xs

private theorem denom_pos (xs : List Nat) : 0 < denom xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos (by omega : 0<x+2) ih

def ofPath (xs : List Nat) : Ratio := ⟨numer xs,denom xs,denom_pos xs⟩

private theorem numer_append (xs ys : List Nat) : numer (xs++ys)=numer xs*numer ys := by
  induction xs with
  | nil => simp [numer]
  | cons x xs ih => simp only [List.cons_append,numer,ih,Nat.mul_assoc]

private theorem denom_append (xs ys : List Nat) : denom (xs++ys)=denom xs*denom ys := by
  induction xs with
  | nil => simp [denom]
  | cons x xs ih => simp only [List.cons_append,denom,ih,Nat.mul_assoc]

/-- Each successive offset is at least twice the preceding offset. -/
def Grows (p : Nat) : List Nat → Prop
  | [] => True
  | y::ys => 2*p≤y ∧ Grows y ys

/-- The reciprocal product of a path tail is at least p/(p+1) whenever its
first offset is at least 2p and the offsets continue doubling. -/
theorem tail_product {p : Nat} {xs : List Nat} (h : Grows p xs) :
    p*denom xs ≤ (p+1)*numer xs := by
  induction xs generalizing p with
  | nil => simp [denom,numer]
  | cons y ys ih =>
    obtain ⟨gap,rest⟩ := h
    have small : p*(y+2) ≤ (p+1)*y := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
      omega
    calc
      _ = (p*(y+2))*denom ys := by simp only [denom,Nat.mul_assoc]
      _ ≤ ((p+1)*y)*denom ys := Nat.mul_le_mul_right _ small
      _ = (p+1)*(y*denom ys) := Nat.mul_assoc _ _ _
      _ ≤ (p+1)*((y+1)*numer ys) := Nat.mul_le_mul_left _ (ih rest)
      _ = _ := rfl

/-- The list contains the specified offset prefix and may end after it. -/
def Continues (pre : List Nat) (p : Nat) (xs : List Nat) : Prop :=
  ∃ ys, xs=pre++ys ∧ Grows p ys

private theorem prefix_cap {pre xs : List Nat} {p a b : Nat}
    (h : Continues pre p xs)
    (cmp : a*(denom pre*(p+1)) ≤ b*(numer pre*p)) : Lower a b (ofPath xs) := by
  obtain ⟨ys,rfl,tail⟩ := h
  apply weaken (a:=numer pre*p) (b:=denom pre*(p+1)) (Nat.mul_pos (denom_pos pre) (Nat.succ_pos p)) _ cmp
  change (numer pre*p)*denom (pre++ys) ≤ (denom pre*(p+1))*numer (pre++ys)
  rw [numer_append,denom_append]
  calc
    _ = (numer pre*denom pre)*(p*denom ys) := by ac_rfl
    _ ≤ (numer pre*denom pre)*((p+1)*numer ys) := Nat.mul_le_mul_left _ (tail_product tail)
    _ = _ := by ac_rfl

/-- Optional paths from leaf 31, after the finite exclusions at 31, 61 and 487. -/
def From31 (xs : List Nat) : Prop :=
  xs=[] ∨ Continues [30] 123 xs ∨ Continues [30,60] 487 xs ∨ Continues [30,60,486] 1947 xs

/-- Optional path from leaf 127; if it continues the first new multiplier is at least 16. -/
def From127 (xs : List Nat) : Prop := xs=[] ∨ Continues [126] 1015 xs

theorem cap31 {xs : List Nat} (h : From31 xs) : Lower 1947 2048 (ofPath xs) := by
  rcases h with rfl | a | a | a
  · unfold Lower
    decide
  · exact prefix_cap a (by decide)
  · exact prefix_cap a (by decide)
  · exact prefix_cap a (by decide)

theorem cap127 {xs : List Nat} (h : From127 xs) : Lower 1015 1024 (ofPath xs) := by
  rcases h with rfl | a
  · unfold Lower
    decide
  · exact prefix_cap a (by decide)

/-- The three terminal groups at X=16 contradict the cyclotomic upper bound on H. -/
theorem exclude_sixteen {x y : List Nat} {other : Ratio} (hx : From31 x) (hy : From127 y)
    (rest : Lower 3071 3072 other)
    (cyclo : Upper 3841 4080 (prod (prod (ofPath x) (ofPath y)) other)) : False :=
  contradiction_of_caps (lower_prod (lower_prod (cap31 hx) (cap127 hy)) rest) cyclo (by decide)

/-- If 13 is absent at X=4, the filtered path from 7 and the other terminal
paths cannot satisfy the cyclotomic product inequality. -/
theorem exclude_without_thirteen {a x y : List Nat} {other : Ratio}
    (main : Continues [6] 111 a) (hx : From31 x) (hy : From127 y)
    (rest : Lower 3071 3072 other)
    (cyclo : Upper 48 59 (prod (ofPath a) (prod (prod (ofPath x) (ofPath y)) other))) : False := by
  have primary : Lower 111 128 (ofPath a) := prefix_cap main (by decide)
  exact contradiction_of_caps (lower_prod primary (lower_prod (lower_prod (cap31 hx) (cap127 hy)) rest))
    cyclo (by decide)

/-- With 7 and 13 present but no 103, the non-3 cyclotomic bound is inconsistent
with the terminal at 127 and all higher terminals. -/
theorem exclude_without_103 {a y : List Nat} {other : Ratio}
    (main : Continues [6,12] 207 a) (hy : From127 y) (rest : Lower 3071 3072 other)
    (cyclo : Upper 768 959 (prod (ofPath a) (prod (ofPath y) other))) : False := by
  have primary : Lower 207 256 (ofPath a) := prefix_cap main (by decide)
  exact contradiction_of_caps (lower_prod primary (lower_prod (cap127 hy) rest)) cyclo (by decide)

/-- After 103 is forced, all further terminal exponents are at least 13. -/
theorem exclude_after_103 {a : List Nat} {other : Ratio}
    (main : Continues [6,12,102] 411 a) (rest : Lower 3071 3072 other)
    (cyclo : Upper 768 959 (prod (ofPath a) other)) : False := by
  have primary : Lower 411 512 (ofPath a) := prefix_cap main (by decide)
  exact contradiction_of_caps (lower_prod primary rest) cyclo (by decide)

/-- Product of the reciprocals of all the remaining terminal paths. -/
def forestProduct : List (List Nat) → Ratio
  | [] => ⟨1,1,by decide⟩
  | xs::rest => prod (ofPath xs) (forestProduct rest)

/-- The first terminal has value at least 2D-1. Each following terminal
has at least four times the preceding rank denominator, as occurs for
strictly increasing odd Mersenne exponents. -/
def Separated (D : Nat) : List (List Nat) → Prop
  | [] => True
  | []::_ => False
  | (y::ys)::rest => 2*D ≤ y+2 ∧ Grows y ys ∧ Separated (4*D) rest

private theorem leaf_bound {D y : Nat} {ys : List Nat} (dpos : 0<D)
    (large : 2*D ≤ y+2) (up : Grows y ys) : Lower (D-1) D (ofPath (y::ys)) := by
  have small : (D-1)*(y+2) ≤ D*y := by
    have recover : D-1+1=D := by omega
    have eq := congrArg (fun z : Nat => z*y) recover
    change (D-1+1)*y = D*y at eq
    simp only [Nat.add_mul,Nat.one_mul] at eq
    rw [Nat.mul_add]
    omega
  have pay := tail_product up
  change (D-1)*((y+2)*denom ys) ≤ D*((y+1)*numer ys)
  calc
    _ = ((D-1)*(y+2))*denom ys := by ac_rfl
    _ ≤ (D*y)*denom ys := Nat.mul_le_mul_right _ small
    _ = D*(y*denom ys) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ pay

private theorem grid_product {D : Nat} (big : 2 ≤ D) :
    D*(3*D-4) ≤ (D-1)*(3*D-1) := by
  have e1 := congrArg (fun z : Nat => z*(3*D-1)) (show D-1+1=D by omega)
  have e2 := congrArg (fun z : Nat => D*z) (show 3*D-1+1=3*D by omega)
  have e3 := congrArg (fun z : Nat => D*z) (show 3*D-4+4=3*D by omega)
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at e1 e2 e3
  omega

/-- An arbitrary finite collection of paths with separated terminal ranks
has reciprocal product at least 1-4/(3D). -/
theorem separated_tail {D : Nat} {paths : List (List Nat)} (big : 2 ≤ D)
    (h : Separated D paths) : Lower (3*D-4) (3*D) (forestProduct paths) := by
  induction paths generalizing D with
  | nil =>
    change (3*D-4)*1 ≤ (3*D)*1
    omega
  | cons path rest ih =>
    cases path with
    | nil => exact False.elim h
    | cons y ys =>
      obtain ⟨leaf,up,remaining⟩ := h
      have first := leaf_bound (by omega : 0<D) leaf up
      have last := ih (D:=4*D) (by omega) remaining
      let r := forestProduct rest
      change (3*(4*D)-4)*r.den ≤ (3*(4*D))*r.num at last
      have small : Lower (3*D-1) (3*D) r := by
        change (3*D-1)*r.den ≤ (3*D)*r.num
        apply Nat.le_of_mul_le_mul_left (c:=4) ?_ (by decide)
        rw [show 3*(4*D)-4=4*(3*D-1) by omega,
            show 3*(4*D)=4*(3*D) by omega] at last
        simpa only [Nat.mul_assoc] using last
      let result := prod (ofPath (y::ys)) r
      have combined := lower_prod first small
      change ((D-1)*(3*D-1))*result.den ≤ (D*(3*D))*result.num at combined
      change (3*D-4)*result.den ≤ (3*D)*result.num
      apply Nat.le_of_mul_le_mul_left (c:=D) ?_ (by omega)
      calc
        _ = (D*(3*D-4))*result.den := by ac_rfl
        _ ≤ ((D-1)*(3*D-1))*result.den := Nat.mul_le_mul_right _ (grid_product big)
        _ ≤ (D*(3*D))*result.num := combined
        _ = _ := by ac_rfl

/-- Applies to the remaining exponent-13-and-up paths in each small-case
contradiction. Their terminal values start at 8191; odd exponents differ by
at least two, which is the factor four in Separated. -/
theorem exponent_thirteen_tail {paths : List (List Nat)} (h : Separated 4096 paths) :
    Lower 3071 3072 (forestProduct paths) :=
  weaken (by decide : 0 < 3*4096) (separated_tail (by decide : 2 ≤ 4096) h) (by decide)

end SquarefreeSupplierCaps
