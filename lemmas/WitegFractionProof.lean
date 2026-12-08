module
prelude
public import WitegFraction
public import Init.ByCases
public import Init.Data.AC
public import Init.Data.Nat.Mod
public import Init.Data.List.Nat.Prod
public import Init.Data.Nat.Order

public section
namespace WitegForest.Fraction

/-- The computed fraction agrees with the reference numerator and positive
denominator. The stored denominator is also required to be positive. -/
structure Represents (x : Fraction) (n d : Nat) : Prop where
  stored_pos : 0 < x.den
  denom_pos : 0 < d
  cross : x.num * d = n * x.den

theorem norm_rep (n d : Nat) (hd : 0 < d) : Represents (norm n d) n d := by
  let g := n.gcd d
  have gd : g ∣ d := Nat.gcd_dvd_right n d
  have gn : g ∣ n := Nat.gcd_dvd_left n d
  have ed : g * (d/g) = d := Nat.mul_div_cancel' gd
  have en : g * (n/g) = n := Nat.mul_div_cancel' gn
  have nz : 0 < d/g := by
    by_cases h : d/g = 0
    · rw [h, Nat.mul_zero] at ed
      omega
    · exact Nat.pos_of_ne_zero h
  refine ⟨nz, hd, ?_⟩
  change n/g * d = n * (d/g)
  calc
    n/g * d = n/g * (g * (d/g)) := congrArg (n/g * ·) ed.symm
    _ = (g * (n/g)) * (d/g) := by ac_rfl
    _ = n * (d/g) := by rw [en]

theorem transfer {x : Fraction} {a b n d : Nat} (h : Represents x a b)
    (hd : 0 < d) (eq : a*d = n*b) : Represents x n d := by
  refine ⟨h.stored_pos,hd,?_⟩
  apply Nat.eq_of_mul_eq_mul_right h.denom_pos
  calc
    x.num*d*b = (x.num*b)*d := by ac_rfl
    _ = (a*d)*x.den := by rw [h.cross]; ac_rfl
    _ = n*x.den*b := by rw [eq]; ac_rfl

theorem mul_rep {x y : Fraction} {n d m f : Nat}
    (hx : Represents x n d) (hy : Represents y m f) :
    Represents (mul x y) (n*m) (d*f) := by
  apply transfer (norm_rep _ _ (Nat.mul_pos hx.stored_pos hy.stored_pos))
    (Nat.mul_pos hx.denom_pos hy.denom_pos)
  calc
    x.num*y.num*(d*f) = (x.num*d)*(y.num*f) := by ac_rfl
    _ = n*m*(x.den*y.den) := by rw [hx.cross,hy.cross]; ac_rfl

private theorem cross_left {x y : Fraction} {n d f : Nat} (hx : Represents x n d) :
    x.num*y.den*(d*f) = (n*f)*(x.den*y.den) := by
  calc
    _ = (x.num*d)*(f*y.den) := by ac_rfl
    _ = _ := by rw [hx.cross]; ac_rfl

private theorem cross_right {x y : Fraction} {m f d : Nat} (hy : Represents y m f) :
    y.num*x.den*(d*f) = (m*d)*(x.den*y.den) := by
  calc
    _ = (y.num*f)*(x.den*d) := by ac_rfl
    _ = _ := by rw [hy.cross]; ac_rfl

theorem add_rep {x y : Fraction} {n d m f : Nat}
    (hx : Represents x n d) (hy : Represents y m f) :
    Represents (add x y) (n*f+m*d) (d*f) := by
  apply transfer (norm_rep _ _ (Nat.mul_pos hx.stored_pos hy.stored_pos))
    (Nat.mul_pos hx.denom_pos hy.denom_pos)
  rw [Nat.add_mul,Nat.add_mul,cross_left hx,cross_right hy]

theorem sub_rep {x y : Fraction} {n d m f : Nat}
    (hx : Represents x n d) (hy : Represents y m f) :
    Represents (sub x y) (n*f-m*d) (d*f) := by
  apply transfer (norm_rep _ _ (Nat.mul_pos hx.stored_pos hy.stored_pos))
    (Nat.mul_pos hx.denom_pos hy.denom_pos)
  rw [Nat.sub_mul,Nat.sub_mul,cross_left hx,cross_right hy]

/-- The strict comparison used by both pruning branches agrees at all
positive denominators, including the equality boundary. -/
theorem lt_iff {x y : Fraction} {n d m f : Nat}
    (hx : Represents x n d) (hy : Represents y m f) :
    lt x y = true ↔ n*f < m*d := by
  change decide (x.num*y.den < y.num*x.den) = true ↔ _
  rw [decide_eq_true_eq]
  have stored := Nat.mul_pos hx.stored_pos hy.stored_pos
  have reference := Nat.mul_pos hx.denom_pos hy.denom_pos
  constructor
  · intro h
    have lift := Nat.mul_lt_mul_of_pos_right h reference
    rw [cross_left hx,cross_right hy] at lift
    exact Nat.lt_of_mul_lt_mul_right lift
  · intro h
    have lift := Nat.mul_lt_mul_of_pos_right h stored
    rw [← cross_left hx,← cross_right hy] at lift
    exact Nat.lt_of_mul_lt_mul_right lift

private theorem fold_product_rep (xs : List Fraction) (acc : Fraction) (n d : Nat)
    (accRep : Represents acc n d) (pos : ∀ x ∈ xs, 0 < x.den) :
    Represents (xs.foldl mul acc) (n*(xs.map Fraction.num).prod) (d*(xs.map Fraction.den).prod) := by
  induction xs generalizing acc n d with
  | nil => simpa using accRep
  | cons x xs ih =>
    have xp := pos x (by simp)
    have own : Represents x x.num x.den := ⟨xp, xp, rfl⟩
    have next := ih (mul acc x) (n*x.num) (d*x.den) (mul_rep accRep own)
      (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    simpa only [List.foldl_cons, List.map_cons, List.prod_cons, Nat.mul_assoc] using next

/-- The folded forest product has the numerator and denominator of the
unreduced product, including the empty-list identity. -/
theorem product_rep (xs : List Fraction) (pos : ∀ x ∈ xs, 0 < x.den) :
    Represents (product xs) (xs.map Fraction.num).prod (xs.map Fraction.den).prod := by
  have oneRep : Represents one 1 1 := ⟨by decide, by decide, rfl⟩
  simpa only [product, Nat.one_mul] using fold_product_rep xs one 1 1 oneRep pos

end WitegForest.Fraction
