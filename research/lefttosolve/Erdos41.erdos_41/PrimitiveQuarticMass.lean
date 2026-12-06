module

prelude
public import IntegerHistogram
public import Init.Data.List.Lemmas

@[expose] public section
namespace Erdos41.PrimitiveQuarticMass
open IntegerHistogram

theorem total_mono {α : Type} (l : List α) (f g : α → Int)
    (le : ∀x∈l, f x≤g x) : total f l ≤ total g l := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    have a := le x (by simp)
    have b := ih (fun y hy => le y (List.mem_cons_of_mem _ hy))
    simp only [total]
    omega

theorem total_add {α : Type} (l : List α) (f g : α → Int) :
    total (fun x => f x+g x) l = total f l+total g l := by
  induction l with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih]; omega

theorem total_flip {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    total (fun x => total (f x) ys) xs =
    total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    simp only [total]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total]; omega
  | cons x xs ih =>
    simp only [total,ih]
    exact (total_add ys (f x) (fun y => total (fun v => f v y) xs)).symm

private theorem pays (sites : List Nat) (x : Nat) (c : Int) (hc : 0≤c) :
    (x∈sites → c≤total (fun y => if x=y then c else 0) sites) ∧
    0≤total (fun y => if x=y then c else 0) sites := by
  induction sites with
  | nil => simp [total]
  | cons y ys ih =>
    rcases ih with ⟨one,zero⟩
    rcases Decidable.em (x=y) with eq|eq
    · simp only [total,if_pos eq]
      constructor
      · intro _
        omega
      · omega
    · simp only [total,if_neg eq,Int.zero_add]
      exact ⟨fun h => one ((List.mem_cons.mp h).resolve_left eq),zero⟩

private theorem count_mass {α : Type} (rows : List α) (coord : α → Nat) (x : Nat) (c : Int) :
    total (fun r => if coord r=x then c else 0) rows =
      (((rows.filter fun r => decide (coord r=x)).length:Int)*c) := by
  induction rows with
  | nil => simp [total]
  | cons r rs ih =>
    rcases Decidable.em (coord r=x) with eq|eq
    · simp [total,List.filter_cons,eq,ih,Int.add_mul,Int.mul_add,Int.add_comm]
    · simp [total,List.filter_cons,eq,ih]

private theorem total_double (w : Nat → Int) (sites : List Nat) :
    total (fun x => 2*w x) sites=2*total w sites := by
  induction sites with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih]; omega

/-- Bound a finite weighted marginal by the maximum multiplicity two. Site
lists may contain duplicates, and the bound is for arbitrary nonnegative
integer weights. -/
theorem marginal {α : Type} (rows : List α) (sites : List Nat)
    (coord : α → Nat) (w : Nat → Int) (nonneg : ∀ x,0≤w x)
    (inside : ∀r∈rows,coord r∈sites)
    (degree : ∀x∈sites,(rows.filter fun r => decide (coord r=x)).length≤2) :
    total (fun r => w (coord r)) rows ≤ 2*total w sites := by
  let f (r : α) (x : Nat) := if coord r=x then w x else 0
  have low : total (fun r => w (coord r)) rows ≤ total (fun r => total (f r) sites) rows := by
    apply total_mono
    intro r hr
    have step := (pays sites (coord r) (w (coord r)) (nonneg _)).1 (inside r hr)
    have same : (fun x => if coord r=x then w (coord r) else 0) = f r := by
      funext x
      rcases Decidable.em (coord r=x) with eq|eq <;> simp [f,eq]
    rw [same] at step
    exact step
  rw [total_flip] at low
  have upper : total (fun x => total (fun r => f r x) rows) sites ≤
      total (fun x => 2*w x) sites := by
    apply total_mono
    intro x hx
    change total (fun r => if coord r=x then w x else 0) rows ≤ _
    rw [count_mass]
    have h : (((rows.filter fun r => decide (coord r=x)).length:Int))≤2 := by
      have := degree x hx
      omega
    exact Int.mul_le_mul_of_nonneg_right h (nonneg x)
  rw [total_double] at upper
  exact Int.le_trans low upper

private theorem fourth_nonnegative (x : Int) : 0≤x^4 := by
  have equal : x^4=(x^2)^2 := by grind
  rw [equal]
  exact Int.sq_nonneg _

/-- The four-variable arithmetic-geometric-mean inequality, with no
division and with all signed integer inputs allowed. -/
theorem four_product (a b c d : Int) : 4*(a*b*c*d)≤a^4+b^4+c^4+d^4 := by
  have id : a^4+b^4+c^4+d^4-4*(a*b*c*d) =
      (a^2-b^2)^2+(c^2-d^2)^2+2*(a*b-c*d)^2 := by grind
  have x := Int.sq_nonneg (a^2-b^2)
  have y := Int.sq_nonneg (c^2-d^2)
  have z := Int.sq_nonneg (a*b-c*d)
  omega

/-- Arithmetic upper bound for the nonproduct pair weights used by the
finite integer smoothing certificate. -/
theorem pair_product (a b c d : Int) :
    (a^2+b^2)*(c^2+d^2)≤a^4+b^4+c^4+d^4 := by
  have id : 2*(a^4+b^4+c^4+d^4-(a^2+b^2)*(c^2+d^2)) =
      (a^2-c^2)^2+(a^2-d^2)^2+(b^2-c^2)^2+(b^2-d^2)^2 := by grind
  have e₁ := Int.sq_nonneg (a^2-c^2)
  have e₂ := Int.sq_nonneg (a^2-d^2)
  have e₃ := Int.sq_nonneg (b^2-c^2)
  have e₄ := Int.sq_nonneg (b^2-d^2)
  omega

private theorem four_marginals {α : Type} (rows : List α) (sites : List Nat)
    (a b c d : α → Nat) (w : Nat → Int) (v : α → Int) (K : Int)
    (point : ∀ r, K*v r≤(w (a r))^4+(w (b r))^4+(w (c r))^4+(w (d r))^4)
    (marg : ∀ coord ∈ [a,b,c,d], (∀r∈rows,coord r∈sites) ∧
      (∀x∈sites,(rows.filter fun r => decide (coord r=x)).length≤2)) :
    K*total v rows≤8*total (fun x => (w x)^4) sites := by
  have bound (coord : α → Nat) (hc : coord∈[a,b,c,d]) :=
    marginal rows sites coord (fun x => (w x)^4) (fun x => fourth_nonnegative _)
      (marg coord hc).1 (marg coord hc).2
  have ha := bound a (by simp)
  have hb := bound b (by simp)
  have hc := bound c (by simp)
  have hd := bound d (by simp)
  have sum : K*total v rows ≤
      total (fun r => (w (a r))^4) rows + total (fun r => (w (b r))^4) rows +
      total (fun r => (w (c r))^4) rows + total (fun r => (w (d r))^4) rows := by
    clear ha hb hc hd bound marg
    induction rows with
    | nil => simp [total]
    | cons r rs ih =>
      have h := point r
      simp only [total,Int.mul_add]
      omega
  omega

/-- A multiplicity-two bound on each coordinate controls arbitrary signed
integer vertex weights. -/
theorem weighted_primitive {α : Type} (rows : List α) (sites : List Nat)
    (a b c d : α → Nat) (w : Nat → Int)
    (marg : ∀ coord ∈ [a,b,c,d], (∀r∈rows,coord r∈sites) ∧
      (∀x∈sites,(rows.filter fun r => decide (coord r=x)).length≤2)) :
    total (fun r => w (a r)*w (b r)*w (c r)*w (d r)) rows ≤
      2*total (fun x => (w x)^4) sites := by
  have h := four_marginals rows sites a b c d w
    (fun r => w (a r)*w (b r)*w (c r)*w (d r)) 4
    (fun r => four_product (w (a r)) (w (b r)) (w (c r)) (w (d r))) marg
  omega

/-- The pair weight at (i,j) is the sum w(i)²+w(j)². -/
theorem weighted_pairs {α : Type} (rows : List α) (sites : List Nat)
    (a b c d : α → Nat) (w : Nat → Int)
    (marg : ∀ coord ∈ [a,b,c,d], (∀r∈rows,coord r∈sites) ∧
      (∀x∈sites,(rows.filter fun r => decide (coord r=x)).length≤2)) :
    total (fun r => ((w (a r))^2+(w (b r))^2)*((w (c r))^2+(w (d r))^2)) rows ≤
      8*total (fun x => (w x)^4) sites := by
  have h := four_marginals rows sites a b c d w
    (fun r => ((w (a r))^2+(w (b r))^2)*((w (c r))^2+(w (d r))^2)) 1
    (fun r => (by simpa only [Int.one_mul] using
      pair_product (w (a r)) (w (b r)) (w (c r)) (w (d r)))) marg
  simpa only [Int.one_mul] using h

end Erdos41.PrimitiveQuarticMass
#print axioms Erdos41.PrimitiveQuarticMass.marginal
#print axioms Erdos41.PrimitiveQuarticMass.four_product
#print axioms Erdos41.PrimitiveQuarticMass.weighted_primitive
#print axioms Erdos41.PrimitiveQuarticMass.weighted_pairs
