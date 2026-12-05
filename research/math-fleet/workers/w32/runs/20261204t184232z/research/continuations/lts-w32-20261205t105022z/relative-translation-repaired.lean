-- Append to the verified 403-declaration helper source.
open Finset

namespace Fleet661

theorem affineOuterDet (x y u v t : ℝ) :
    ((1-t)*x^2+t*u^2)*((1-t)*y^2+t*v^2) -
      ((1-t)*x*y+t*u*v)^2 = t*(1-t)*(x*v-y*u)^2 := by
  ring

theorem affineOuterLine_rankOne (x y u v t : ℝ)
    (hcross : x*v-y*u ≠ 0)
    (h : ((1-t)*x^2+t*u^2)*((1-t)*y^2+t*v^2) -
      ((1-t)*x*y+t*u*v)^2 = 0) : t = 0 ∨ t = 1 := by
  rw [affineOuterDet] at h
  rcases mul_eq_zero.mp h with h' | h'
  · rcases mul_eq_zero.mp h' with ht | ht
    · exact Or.inl ht
    · exact Or.inr (by linarith)
  · exact False.elim ((pow_ne_zero 2 hcross) h')

theorem affineGram_two_collision_relations
    (p q r u v w a b c : ℝ)
    (h1 : p*a+q*b+r*c = 0) (h2 : u*a+v*b+w*c = 0) :
    (p*v-q*u)*a = (q*w-r*v)*c ∧
    (p*v-q*u)*b = (r*u-p*w)*c := by
  constructor
  · linear_combination v*h1-q*h2
  · linear_combination p*h2-u*h1

def eisensteinSquaredDelta (p q : ℤ × ℤ) : ℤ :=
  (p.1-q.1)^2+(p.1-q.1)*(p.2-q.2)+(p.2-q.2)^2

def eisensteinCrossPalette (A B : Finset (ℤ × ℤ)) : Finset ℤ :=
  (A ×ˢ B).image fun p => eisensteinSquaredDelta p.1 p.2

def eisensteinTwelveA : Finset (ℤ × ℤ) :=
  {(0,0),(1,-2),(1,1),(2,-1),(2,2),(3,-3),(3,0),(4,-2),(4,1),(5,-4),(5,-1),(6,-3)}

def eisensteinTwelveB : Finset (ℤ × ℤ) :=
  {(1,-1),(1,0),(2,-2),(2,0),(2,1),(3,-2),(3,-1),(3,1),(4,-3),(4,-1),(4,0),(5,-3)}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem eisensteinTwelve_certificate :
    eisensteinTwelveA.card = 12 ∧ eisensteinTwelveB.card = 12 ∧
    Disjoint eisensteinTwelveA eisensteinTwelveB ∧
    eisensteinCrossPalette eisensteinTwelveA eisensteinTwelveB = {1,4,7,13,16,19} := by
  decide

end Fleet661

namespace Fleet661

theorem relativeGram_translate_difference (a b c x y u v t s : ℝ) :
    (a*(x+t)^2+2*b*(x+t)*(y+s)+c*(y+s)^2) -
      (a*(u+t)^2+2*b*(u+t)*(v+s)+c*(v+s)^2) =
      a*(x^2-u^2)+2*b*(x*y-u*v)+c*(y^2-v^2)+
        2*(a*t+b*s)*(x-u)+2*(b*t+c*s)*(y-v) := by
  ring

theorem relativeTranslation_two_collision_lines (a b c d e f x y : ℝ)
    (h1 : a*x+b*y = c) (h2 : d*x+e*y = f) :
    (a*e-b*d)*x = c*e-b*f ∧ (a*e-b*d)*y = a*f-d*c := by
  constructor
  · linear_combination e*h1-b*h2
  · linear_combination a*h2-d*h1

theorem circle_quadratic_parameter_clear (a b c d e f s : ℝ) :
    a*(1-s^2)^2+2*b*(1-s^2)*(2*s)+c*(2*s)^2+
      2*d*(1-s^2)*(1+s^2)+2*e*(2*s)*(1+s^2)+f*(1+s^2)^2 =
    (a-2*d+f)*s^4+(-4*b+4*e)*s^3+(-2*a+4*c+2*f)*s^2+
      (4*b+4*e)*s+(a+2*d+f) := by
  ring

theorem circle_quadratic_zero_coefficients (a b c d e f : ℝ)
    (h4 : a-2*d+f = 0) (h3 : -4*b+4*e = 0)
    (h2 : -2*a+4*c+2*f = 0) (h1 : 4*b+4*e = 0)
    (h0 : a+2*d+f = 0) :
    b = 0 ∧ c = a ∧ d = 0 ∧ e = 0 ∧ f = -a := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

def shiftedTwelveSquareA : Finset (ℤ × ℤ) :=
  eisensteinTwelveA.image fun p => (2*p.1+1, 2*p.2+1)

def shiftedTwelveSquareB : Finset (ℤ × ℤ) :=
  eisensteinTwelveB.image fun p => (2*p.1, 2*p.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem shiftedTwelveSquare_certificate :
    shiftedTwelveSquareA.card = 12 ∧ shiftedTwelveSquareB.card = 12 ∧
    Disjoint shiftedTwelveSquareA shiftedTwelveSquareB ∧
    integerCrossPalette shiftedTwelveSquareA shiftedTwelveSquareB =
      {2,10,26,34,50,58,74,82,98,106,130,146} := by
  decide

theorem shiftedTwelveSquare_actual_count :
    (Erdos661.crossDistanceSet (shiftedTwelveSquareA.image integerPlanePoint)
      (shiftedTwelveSquareB.image integerPlanePoint)).card = 12 := by
  rw [integer_crossDistanceSet_card, shiftedTwelveSquare_certificate.2.2.2]
  decide

noncomputable def eisensteinPlanePoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ)+(p.2 : ℝ)/2, Real.sqrt 3*(p.2 : ℝ)/2]

theorem eisensteinPlanePoint_injective : Function.Injective eisensteinPlanePoint := by
  intro p q h
  have hx := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
  have hy := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
  change (p.1 : ℝ)+(p.2 : ℝ)/2 = (q.1 : ℝ)+(q.2 : ℝ)/2 at hx
  change Real.sqrt 3*(p.2 : ℝ)/2 = Real.sqrt 3*(q.2 : ℝ)/2 at hy
  have hmul : Real.sqrt 3*((p.2 : ℝ)-(q.2 : ℝ)) = 0 := by
    linear_combination 2*hy
  have hs : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hy' : (p.2 : ℝ) = (q.2 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hs)
  have hx' : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
  exact Prod.ext (by exact_mod_cast hx') (by exact_mod_cast hy')

lemma eisensteinPlanePoint_dist_sq (p q : ℤ × ℤ) :
    dist (eisensteinPlanePoint p) (eisensteinPlanePoint q) ^ 2 =
      (eisensteinSquaredDelta p q : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist ((p.1 : ℝ)+(p.2 : ℝ)/2) ((q.1 : ℝ)+(q.2 : ℝ)/2) ^ 2 +
    dist (Real.sqrt 3*(p.2 : ℝ)/2) (Real.sqrt 3*(q.2 : ℝ)/2) ^ 2 =
      (eisensteinSquaredDelta p q : ℝ)
  simp only [Real.dist_eq, sq_abs, eisensteinSquaredDelta, Int.cast_add,
    Int.cast_mul, Int.cast_pow, Int.cast_sub]
  have hs : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((p.2 : ℝ)-(q.2 : ℝ))^2/4*hs

theorem eisenstein_crossDistanceSet_eq (A B : Finset (ℤ × ℤ)) :
    Erdos661.crossDistanceSet (A.image eisensteinPlanePoint) (B.image eisensteinPlanePoint) =
      (eisensteinCrossPalette A B).image (fun t : ℤ => Real.sqrt (t : ℝ)) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_image.mpr
    refine ⟨eisensteinSquaredDelta p q, Finset.mem_image.mpr
      ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, rfl⟩, ?_⟩
    rw [← eisensteinPlanePoint_dist_sq, Real.sqrt_sq (dist_nonneg : 0 ≤
      dist (eisensteinPlanePoint p) (eisensteinPlanePoint q))]
  · intro hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    apply Finset.mem_image.mpr
    refine ⟨(eisensteinPlanePoint p, eisensteinPlanePoint q), Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩, ?_⟩
    change dist (eisensteinPlanePoint p) (eisensteinPlanePoint q) =
      Real.sqrt (eisensteinSquaredDelta p q : ℝ)
    rw [← eisensteinPlanePoint_dist_sq, Real.sqrt_sq (dist_nonneg : 0 ≤
      dist (eisensteinPlanePoint p) (eisensteinPlanePoint q))]

theorem eisenstein_crossDistanceSet_card (A B : Finset (ℤ × ℤ)) :
    (Erdos661.crossDistanceSet (A.image eisensteinPlanePoint) (B.image eisensteinPlanePoint)).card =
      (eisensteinCrossPalette A B).card := by
  classical
  rw [eisenstein_crossDistanceSet_eq]
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hn (t : ℤ) (ht : t ∈ eisensteinCrossPalette A B) : 0 ≤ (t : ℝ) := by
    obtain ⟨⟨p, q⟩, _, rfl⟩ := Finset.mem_image.mp ht
    change 0 ≤ (eisensteinSquaredDelta p q : ℝ)
    rw [← eisensteinPlanePoint_dist_sq]
    positivity
  have hxy := congrArg (fun z : ℝ => z ^ 2) he
  change Real.sqrt (x : ℝ) ^ 2 = Real.sqrt (y : ℝ) ^ 2 at hxy
  rw [Real.sq_sqrt (hn x hx), Real.sq_sqrt (hn y hy)] at hxy
  exact_mod_cast hxy

/-- Feed any exact integer cross-palette certificate into the canonical plane minimum. -/
theorem minimalCrossDistances_le_eisensteinCrossPalette
    (n : ℕ) (A B : Finset (ℤ × ℤ)) (ha : n ≤ A.card) (hb : n ≤ B.card)
    (hab : Disjoint A B) :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n ≤
      (eisensteinCrossPalette A B).card := by
  classical
  have hab' : Disjoint (A.image eisensteinPlanePoint) (B.image eisensteinPlanePoint) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hz'
    have hqp := eisensteinPlanePoint_injective he
    exact Finset.disjoint_left.mp hab hp (hqp ▸ hq)
  have h := minimalCrossDistances_le_of_large_disjoint n
    (A.image eisensteinPlanePoint) (B.image eisensteinPlanePoint)
    (by simpa only [Finset.card_image_of_injective _ eisensteinPlanePoint_injective] using ha)
    (by simpa only [Finset.card_image_of_injective _ eisensteinPlanePoint_injective] using hb) hab'
  rwa [eisenstein_crossDistanceSet_card] at h

theorem minimalCrossDistances_12_le_eisenstein :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 12 ≤ 6 := by
  obtain ⟨ha, hb, hab, hpal⟩ := eisensteinTwelve_certificate
  have h := minimalCrossDistances_le_eisensteinCrossPalette 12
    eisensteinTwelveA eisensteinTwelveB ha.ge hb.ge hab
  rw [hpal] at h
  exact h.trans (by decide)

end Fleet661
