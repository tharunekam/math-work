import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order

/-! A rational fifth row of a square-additive rectangle from four points on a quadratic.
The calculation is valid over any field. The four row labels have to be distinct. -/

namespace SquareAdditive.QuinticCompletion

variable {K : Type*} [Field K]

def FourDistinct (a b c d : K) : Prop :=
  b ≠ a ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c

def Square (x : K) : Prop := ∃ y, x = y^2

private theorem factor_zero {r x v h : K} (distinct : x ≠ r) (hx : h = 0)
    (hfactor : h = (x-r)*v) : v = 0 :=
  (mul_eq_zero.mp (hfactor.symm.trans hx)).resolve_left (sub_ne_zero.mpr distinct)

private theorem line_zero {a b r s : K} (h : s ≠ r) (hr : a*r+b = 0) (hs : a*s+b = 0) :
    a=0 ∧ b=0 := by
  have combined : (a*s+b)-(a*r+b)=0 := by rw [hr,hs,sub_self]
  have ha := factor_zero h combined (by ring : (a*s+b)-(a*r+b)=(s-r)*a)
  exact ⟨ha,by simpa [ha] using hr⟩

private theorem quad_zero {a b c r s t : K} (hs : s ≠ r) (ht : t ≠ r) (hts : t ≠ s)
    (h : ∀ x ∈ [r,s,t], (a*x+b)*x+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  have q (x : K) (inside : x ∈ [r,s,t]) (ne : x ≠ r) : a*x+(a*r+b)=0 := by
    apply factor_zero ne (show ((a*x+b)*x+c)-((a*r+b)*r+c)=0 by
      rw [h _ inside,h r (by simp),sub_self])
    ring
  obtain ⟨a0,b0⟩ := line_zero hts (q s (by simp) hs) (q t (by simp) ht)
  have b1 : b=0 := by simpa [a0] using b0
  exact ⟨a0,b1,by simpa [a0,b1] using h r (by simp)⟩

private def cubic (a b c d x : K) := ((a*x+b)*x+c)*x+d

private theorem cubic_zero {a b c d r s t u : K} (dist : FourDistinct r s t u)
    (h : ∀ x ∈ [r,s,t,u], cubic a b c d x=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  obtain ⟨hs,ht,hts,hu,hus,hut⟩ := dist
  have remainder (x : K) (inside : x ∈ [s,t,u]) :
      (a*x+(a*r+b))*x+((a*r+b)*r+c)=0 := by
    have ne : x ≠ r := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with e|e|e
      · exact e ▸ hs
      · exact e ▸ ht
      · exact e ▸ hu
    apply factor_zero ne (show cubic a b c d x-cubic a b c d r=0 by
      rw [h x (List.mem_cons_of_mem r inside),h r (by simp),sub_self])
    unfold cubic
    ring
  obtain ⟨a0,b0,c0⟩ := quad_zero hts hus hut remainder
  have b1 : b=0 := by simpa [a0] using b0
  have c1 : c=0 := by simpa [a0,b1] using c0
  exact ⟨a0,b1,c1,by simpa [cubic,a0,b1,c1] using h r (by simp)⟩

private structure MonicFive (K : Type*) where
  k4 : K
  k3 : K
  k2 : K
  k1 : K
  k0 : K

private def MonicFive.evalAt (f : MonicFive K) (x : K) : K :=
  ((((x+f.k4)*x+f.k3)*x+f.k2)*x+f.k1)*x+f.k0

private def MonicFive.slope (f : MonicFive K) (x : K) : K :=
  (((5*x+4*f.k4)*x+3*f.k3)*x+2*f.k2)*x+f.k1

private theorem four_values {p q : MonicFive K} {r s t u : K} (dist : FourDistinct r s t u)
    (top : p.k4=q.k4) (h : ∀ x ∈ [r,s,t,u], p.evalAt x=q.evalAt x) : p=q := by
  have zero (x : K) (inside : x ∈ [r,s,t,u]) :
      cubic (p.k3-q.k3) (p.k2-q.k2) (p.k1-q.k1) (p.k0-q.k0) x=0 := by
    calc
      _ = p.evalAt x-q.evalAt x := by unfold cubic MonicFive.evalAt; rw [top]; ring
      _ = 0 := sub_eq_zero.mpr (h x inside)
  obtain ⟨a,b,c,d⟩ := cubic_zero dist zero
  have ha := sub_eq_zero.mp a
  have hb := sub_eq_zero.mp b
  have hc := sub_eq_zero.mp c
  have hd := sub_eq_zero.mp d
  cases p
  cases q
  simp_all

def productAt (a b c d e x : K) := (x+a)*(x+b)*(x+c)*(x+d)*(x+e)

private def factors (a b c d e : K) : MonicFive K :=
  ⟨a+b+c+d+e, a*(b+c+d+e)+b*(c+d+e)+c*(d+e)+d*e,
   a*(b*(c+d+e)+c*(d+e)+d*e)+b*(c*(d+e)+d*e)+c*d*e,
   a*(b*(c*(d+e)+d*e)+c*d*e)+b*c*d*e, a*b*c*d*e⟩

private theorem factors_eval (a b c d e x : K) :
    (factors a b c d e).evalAt x = productAt a b c d e x := by
  unfold factors MonicFive.evalAt productAt
  ring

def quadratic (A B C x : K) := (A*x+B)*x+C

private def subtractSquare (p : MonicFive K) (A B C : K) : MonicFive K :=
  ⟨p.k4-A^2,p.k3-2*A*B,p.k2-(B^2+2*A*C),p.k1-2*B*C,p.k0-C^2⟩

private theorem subtract_eval (p : MonicFive K) (A B C x : K) :
    (subtractSquare p A B C).evalAt x = p.evalAt x-(quadratic A B C x)^2 := by
  unfold MonicFive.evalAt subtractSquare quadratic
  ring

def extraRow (a b c d e r s t u A : K) := A^2-(a+b+c+d+e)-(r+s+t+u)

private theorem interpolation {a b c d e r s t u A B C : K} (dist : FourDistinct r s t u)
    (through : ∀ x ∈ [r,s,t,u], (quadratic A B C x)^2=productAt a b c d e x) :
    subtractSquare (factors a b c d e) A B C =
    factors (-r) (-s) (-t) (-u) (-extraRow a b c d e r s t u A) := by
  apply four_values dist
  · dsimp [subtractSquare,factors,extraRow]
    ring
  · intro x hx
    rw [subtract_eval,factors_eval,← through x hx,sub_self,factors_eval]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h <;> subst x <;> simp [productAt]

private theorem square_product {x y : K} (hx : Square x) (hy : Square y) : Square (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by ring⟩

private theorem square_from_product {x y : K} (hy : y ≠ 0) (hys : Square y)
    (h : Square (x*y)) : Square x := by
  obtain ⟨v,hv⟩ := hys
  obtain ⟨z,hz⟩ := h
  refine ⟨z/v,?_⟩
  rw [div_pow,← hv,eq_div_iff hy]
  exact hz

/-- A represented column disjoint from all four negative row labels stays represented at the fifth root. -/
theorem fifth_column_regular {a b c d e r s t u A B C : K} (dist : FourDistinct r s t u)
    (through : ∀ x ∈ [r,s,t,u], (quadratic A B C x)^2=productAt a b c d e x)
    (represented : ∀ x ∈ [r,s,t,u], Square (x+a))
    (nz : ∀ x ∈ [r,s,t,u], x+a ≠ 0) : Square (extraRow a b c d e r s t u A+a) := by
  let w := extraRow a b c d e r s t u A
  have ident := congrArg (fun f : MonicFive K => f.evalAt (-a)) (interpolation dist through)
  change (subtractSquare (factors a b c d e) A B C).evalAt (-a) =
      (factors (-r) (-s) (-t) (-u) (-w)).evalAt (-a) at ident
  rw [subtract_eval,factors_eval,factors_eval] at ident
  have lhs : productAt a b c d e (-a)=0 := by simp [productAt]
  rw [lhs,zero_sub] at ident
  let v := (r+a)*(s+a)*(t+a)*(u+a)
  have hv : Square v := square_product (square_product (square_product
    (represented r (by simp)) (represented s (by simp))) (represented t (by simp))) (represented u (by simp))
  have hn : v ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (nz r (by simp)) (nz s (by simp)))
    (nz t (by simp))) (nz u (by simp))
  apply square_from_product hn hv
  refine ⟨quadratic A B C (-a),?_⟩
  calc
    (w+a)*v = -productAt (-r) (-s) (-t) (-u) (-w) (-a) := by unfold v productAt; ring
    _ = (quadratic A B C (-a))^2 := by rw [← ident,neg_neg]

private theorem slope_first (a b c d e : K) :
    (factors a b c d e).slope (-a)=(-a+b)*(-a+c)*(-a+d)*(-a+e) := by
  unfold factors MonicFive.slope
  ring

private theorem subtract_slope (p : MonicFive K) (A B C x : K) :
    (subtractSquare p A B C).slope x = p.slope x - 2*quadratic A B C x*(2*A*x+B) := by
  unfold subtractSquare MonicFive.slope quadratic
  ring

/-- If the column meets the first represented row at zero, the slope at this simple factor determines the new square. -/
theorem fifth_column_branch {a b c d e s t u A B C : K} (dist : FourDistinct (-a) s t u)
    (through : ∀ x ∈ [-a,s,t,u], (quadratic A B C x)^2=productAt a b c d e x)
    (otherCols : ∀ k ∈ [b,c,d,e], Square (-a+k))
    (otherRows : ∀ x ∈ [s,t,u], Square (x+a)) :
    Square (extraRow a b c d e (-a) s t u A+a) := by
  let w := extraRow a b c d e (-a) s t u A
  have qzero : quadratic A B C (-a)=0 := by
    have h := through (-a) (by simp)
    simpa [productAt] using h
  have ident := congrArg (fun f : MonicFive K => f.slope (-a)) (interpolation dist through)
  change (subtractSquare (factors a b c d e) A B C).slope (-a) =
      (factors (-(-a)) (-s) (-t) (-u) (-w)).slope (-a) at ident
  rw [subtract_slope,slope_first,qzero,mul_zero,zero_mul,sub_zero,neg_neg,slope_first] at ident
  let v := (s+a)*(t+a)*(u+a)
  have hn : v ≠ 0 := mul_ne_zero (mul_ne_zero (fun h => dist.1 (eq_neg_of_add_eq_zero_left h))
    (fun h => dist.2.1 (eq_neg_of_add_eq_zero_left h)))
    (fun h => dist.2.2.2.1 (eq_neg_of_add_eq_zero_left h))
  have hv : Square v := square_product (square_product (otherRows s (by simp)) (otherRows t (by simp)))
    (otherRows u (by simp))
  apply square_from_product hn hv
  have hs := square_product (square_product (square_product (otherCols b (by simp)) (otherCols c (by simp)))
    (otherCols d (by simp))) (otherCols e (by simp))
  rw [ident] at hs
  have eq : (w+a)*v = (-a+-s)*(-a+-t)*(-a+-u)*(-a+-w) := by unfold v; ring
  exact eq ▸ hs

/-- The fifth root is represented throughout the five columns, including the columns with a zero input. -/
theorem fifth_row {a b c d e r s t u A B C : K} (dist : FourDistinct r s t u)
    (through : ∀ x ∈ [r,s,t,u], (quadratic A B C x)^2=productAt a b c d e x)
    (grid : ∀ x ∈ [r,s,t,u], ∀ k ∈ [a,b,c,d,e], Square (x+k)) :
    ∀ k ∈ [a,b,c,d,e], Square (extraRow a b c d e r s t u A+k) := by
  have useColumn (f g h i j : K)
      (memCol : ∀ k, k ∈ [f,g,h,i,j] → k ∈ [a,b,c,d,e])
      (total : f+g+h+i+j=a+b+c+d+e)
      (prodEq : ∀ x, productAt f g h i j x=productAt a b c d e x) :
      Square (extraRow a b c d e r s t u A+f) := by
    have grid' (x : K) (hx : x ∈ [r,s,t,u]) (k : K) (hk : k ∈ [f,g,h,i,j]) :
        Square (x+k) := grid x hx k (memCol k hk)
    have through' (x : K) (hx : x ∈ [r,s,t,u]) :
        (quadratic A B C x)^2=productAt f g h i j x := (through x hx).trans (prodEq x).symm
    have branch (R S T U : K) (zero : R+f=0) (diff : FourDistinct R S T U)
        (same : ∀ x, x ∈ [R,S,T,U] → x ∈ [r,s,t,u]) (sum : R+S+T+U=r+s+t+u) :
        Square (extraRow a b c d e r s t u A+f) := by
      have eq : R = -f := eq_neg_of_add_eq_zero_left zero
      subst R
      have z := fifth_column_branch diff (fun x hx => through' x (same x hx))
        (fun k hk => grid' (-f) (same _ (by simp)) k (List.mem_cons_of_mem f hk))
        (fun x hx => grid' x (same _ (List.mem_cons_of_mem (-f) hx)) f (by simp))
      simpa only [extraRow,total,sum] using z
    by_cases hr : r+f=0
    · exact branch r s t u hr dist (fun _ h => h) rfl
    by_cases hs : s+f=0
    · apply branch s r t u hs
      · unfold FourDistinct at dist ⊢
        grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        grind
      · ring
    by_cases ht : t+f=0
    · apply branch t r s u ht
      · unfold FourDistinct at dist ⊢
        grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        grind
      · ring
    by_cases hu : u+f=0
    · apply branch u r s t hu
      · unfold FourDistinct at dist ⊢
        grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        grind
      · ring
    have nz (x : K) (hx : x ∈ [r,s,t,u]) : x+f ≠ 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with eq|eq|eq|eq <;> subst x <;> assumption
    simpa only [extraRow,total] using
      fifth_column_regular dist through' (fun x hx => grid' x hx f (by simp)) nz
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h <;> subst k
  · exact useColumn a b c d e (fun _ h => h) rfl (fun _ => rfl)
  · apply useColumn b a c d e
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      grind
    · ring
    · intro x; unfold productAt; ring
  · apply useColumn c a b d e
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      grind
    · ring
    · intro x; unfold productAt; ring
  · apply useColumn d a b c e
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      grind
    · ring
    · intro x; unfold productAt; ring
  · apply useColumn e a b c d
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      grind
    · ring
    · intro x; unfold productAt; ring

/-- A fifth root distinct from the original four supplies all 25 square incidences. -/
theorem five_by_five_of_quadratic {a b c d e r s t u A B C : K}
    (dist : FourDistinct r s t u) (cols : [a,b,c,d,e].Nodup)
    (through : ∀ x ∈ [r,s,t,u], (quadratic A B C x)^2=productAt a b c d e x)
    (grid : ∀ x ∈ [r,s,t,u], ∀ k ∈ [a,b,c,d,e], Square (x+k))
    (fresh : extraRow a b c d e r s t u A ∉ [r,s,t,u]) :
    ∃ rows columns : List K, rows.length=5 ∧ columns.length=5 ∧ rows.Nodup ∧ columns.Nodup ∧
      ∀ x ∈ rows, ∀ k ∈ columns, Square (x+k) := by
  refine ⟨extraRow a b c d e r s t u A::[r,s,t,u], [a,b,c,d,e], rfl, rfl,
    List.nodup_cons.mpr ⟨fresh,?_⟩,cols,?_⟩
  · unfold FourDistinct at dist
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
      List.nodup_nil,and_true]
    grind
  · intro x hx k hk
    rcases List.mem_cons.mp hx with eq|mem
    · exact eq ▸ fifth_row dist through grid k hk
    · exact grid x mem k hk

#print axioms five_by_five_of_quadratic

end SquareAdditive.QuinticCompletion

namespace SquareAdditive.QuinticCompletion

/-- Clear a finite list of rational denominators using a positive integer. -/
private theorem clear_list (qs : List ℚ) :
    ∃ d : ℕ, 0<d ∧ ∀ q ∈ qs, ∃ z : ℤ, (z : ℚ)=(d : ℚ)*q := by
  induction qs with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons q qs ih =>
    obtain ⟨d,hd,clear⟩ := ih
    refine ⟨d*q.den,Nat.mul_pos hd q.den_pos,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e|mem
    · subst x
      refine ⟨(d : ℤ)*q.num,?_⟩
      push_cast
      rw [← Rat.mul_den_eq_num q]
      ring
    · obtain ⟨z,hz⟩ := clear x mem
      refine ⟨(q.den : ℤ)*z,?_⟩
      push_cast
      rw [hz]
      ring

/-- Translate signed row and column labels in opposite directions while preserving every sum. -/
private theorem translate_integer_grid (R C : Finset ℤ) (nonempty : R.Nonempty)
    (grid : ∀ x ∈ R, ∀ y ∈ C, ∃ z : ℤ, x+y=z^2) :
    ∃ A B : Finset ℕ, A.card=R.card ∧ B.card=C.card ∧ ∀ a ∈ A, ∀ b ∈ B, IsSquare (a+b) := by
  classical
  let m := R.min' nonempty
  have rnon (x : ℤ) (hx : x ∈ R) : 0 ≤ x-m := sub_nonneg.mpr (R.min'_le x hx)
  have cnon (y : ℤ) (hy : y ∈ C) : 0 ≤ y+m := by
    obtain ⟨z,hz⟩ := grid m (R.min'_mem nonempty) y hy
    rw [add_comm,hz]
    exact sq_nonneg z
  let f (x : ℤ) := (x-m).toNat
  let g (y : ℤ) := (y+m).toNat
  have castf (x : ℤ) (hx : x ∈ R) : (f x : ℤ)=x-m := Int.toNat_of_nonneg (rnon x hx)
  have castg (y : ℤ) (hy : y ∈ C) : (g y : ℤ)=y+m := Int.toNat_of_nonneg (cnon y hy)
  refine ⟨R.image f,C.image g,Finset.card_image_of_injOn ?_,Finset.card_image_of_injOn ?_,?_⟩
  · intro x hx y hy eq
    have ch := congrArg (fun n : ℕ => (n : ℤ)) eq
    rw [castf x hx,castf y hy] at ch
    exact sub_left_inj.mp ch
  · intro x hx y hy eq
    have ch := congrArg (fun n : ℕ => (n : ℤ)) eq
    rw [castg x hx,castg y hy] at ch
    exact add_right_cancel ch
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz⟩ := grid x hx y hy
    refine ⟨z.natAbs,?_⟩
    apply (Nat.cast_inj (R:=ℤ)).mp
    rw [Nat.cast_add,castf x hx,castg y hy,Int.natAbs_mul_self]
    calc
      x-m+(y+m)=x+y := by ring
      _=z*z := hz.trans (pow_two z)

/-- Clear all square roots simultaneously, then translate. The two finite sets keep their original sizes. -/
theorem natural_grid_of_rational (rows cols : List ℚ) (R0 : rows ≠ [])
    (rows_nd : rows.Nodup) (cols_nd : cols.Nodup)
    (grid : ∀ x ∈ rows, ∀ y ∈ cols, Square (x+y)) :
    ∃ A B : Finset ℕ, A.card=rows.length ∧ B.card=cols.length ∧
      ∀ a ∈ A, ∀ b ∈ B, IsSquare (a+b) := by
  classical
  let root (x y : ℚ) := if h : x ∈ rows ∧ y ∈ cols then (grid x h.1 y h.2).choose else 0
  have root_eq (x y : ℚ) (hx : x ∈ rows) (hy : y ∈ cols) : x+y=(root x y)^2 := by
    simpa only [root,dif_pos (And.intro hx hy)] using (grid x hx y hy).choose_spec
  let S := rows++cols++rows.flatMap (fun x => cols.map (root x))
  have rmem (x : ℚ) (hx : x ∈ rows) : x ∈ S :=
    List.mem_append_left _ (List.mem_append_left _ hx)
  have cmem (y : ℚ) (hy : y ∈ cols) : y ∈ S :=
    List.mem_append_left _ (List.mem_append_right _ hy)
  have smem (x y : ℚ) (hx : x ∈ rows) (hy : y ∈ cols) : root x y ∈ S :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩)
  obtain ⟨D,hD,clear⟩ := clear_list S
  let lift (x : ℚ) := if h : x ∈ S then (clear x h).choose else 0
  have convert (x : ℚ) (hx : x ∈ S) : ((lift x : ℤ) : ℚ)=(D : ℚ)*x := by
    simpa only [lift,dif_pos hx] using (clear x hx).choose_spec
  let scale (x : ℚ) := (D : ℤ)*lift x
  have scaled (x : ℚ) (hx : x ∈ S) : ((scale x : ℤ) : ℚ)=(D : ℚ)^2*x := by
    unfold scale
    push_cast
    rw [convert x hx]
    ring
  have injective (x y : ℚ) (hx : x ∈ S) (hy : y ∈ S) (h : scale x=scale y) : x=y := by
    have ch := congrArg (fun z : ℤ => (z : ℚ)) h
    rw [scaled x hx,scaled y hy] at ch
    exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast Nat.ne_of_gt hD : (D:ℚ) ≠ 0)) ch
  let R := rows.toFinset.image scale
  let C := cols.toFinset.image scale
  have rcard : R.card=rows.length := by
    rw [show R=rows.toFinset.image scale from rfl,Finset.card_image_of_injOn,
      List.toFinset_card_of_nodup rows_nd]
    exact fun x hx y hy h => injective x y (rmem x (List.mem_toFinset.mp hx))
      (rmem y (List.mem_toFinset.mp hy)) h
  have ccard : C.card=cols.length := by
    rw [show C=cols.toFinset.image scale from rfl,Finset.card_image_of_injOn,
      List.toFinset_card_of_nodup cols_nd]
    exact fun x hx y hy h => injective x y (cmem x (List.mem_toFinset.mp hx))
      (cmem y (List.mem_toFinset.mp hy)) h
  have signed (a : ℤ) (ha : a ∈ R) (b : ℤ) (hb : b ∈ C) : ∃ z : ℤ, a+b=z^2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have rx := List.mem_toFinset.mp hx
    have cy := List.mem_toFinset.mp hy
    refine ⟨lift (root x y),Rat.intCast_injective ?_⟩
    push_cast
    rw [scaled x (rmem x rx),scaled y (cmem y cy),convert _ (smem x y rx cy)]
    calc
      _=(D:ℚ)^2*(x+y) := by ring
      _=((D:ℚ)*root x y)^2 := by rw [root_eq x y rx cy]; ring
  have nonempty : R.Nonempty := Finset.card_pos.mp (by
    rw [rcard]
    exact List.length_pos_iff.mpr R0)
  obtain ⟨A,B,ra,cb,g⟩ := translate_integer_grid R C nonempty signed
  exact ⟨A,B,ra.trans rcard,cb.trans ccard,g⟩

theorem natural_five_by_five_of_quadratic {a b c d e r s t u A B C : ℚ}
    (dist : FourDistinct r s t u) (cols : [a,b,c,d,e].Nodup)
    (through : ∀ x ∈ [r,s,t,u], (quadratic A B C x)^2=productAt a b c d e x)
    (grid : ∀ x ∈ [r,s,t,u], ∀ k ∈ [a,b,c,d,e], Square (x+k))
    (fresh : extraRow a b c d e r s t u A ∉ [r,s,t,u]) :
    ∃ X Y : Finset ℕ, X.card=5 ∧ Y.card=5 ∧ ∀ x ∈ X, ∀ y ∈ Y, IsSquare (x+y) := by
  obtain ⟨rs,cs,rlen,clen,rnd,cnd,h⟩ := five_by_five_of_quadratic dist cols through grid fresh
  have R0 : rs ≠ [] := by intro e; simp [e] at rlen
  obtain ⟨X,Y,hX,hY,hXY⟩ := natural_grid_of_rational rs cs R0 rnd cnd h
  exact ⟨X,Y,hX.trans rlen,hY.trans clen,hXY⟩

#print axioms natural_five_by_five_of_quadratic
end SquareAdditive.QuinticCompletion
