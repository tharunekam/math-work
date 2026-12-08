import Mathlib

namespace W50.OddResidueTable

def sq {V : Type*} (P : V → Fin 2 → ℝ) (i j : V) : ℝ :=
  (P i 0-P j 0)^2+(P i 1-P j 1)^2

def mark {R V : Type*} [CommRing R] (D : V → V → R) (a b i : V) : R :=
  D a b + D a i - D b i

def residual {R V : Type*} [CommRing R] (D : V → V → R) (a b i j : V) : R :=
  2*D a b*(D a i+D a j-D i j)-mark D a b i*mark D a b j

def area {V : Type*} (P : V → Fin 2 → ℝ) (a b i : V) : ℝ :=
  (P b 0-P a 0)*(P i 1-P a 1)-(P b 1-P a 1)*(P i 0-P a 0)

theorem real_residual {V : Type*} (P : V → Fin 2 → ℝ) (a b i j : V) :
    residual (sq P) a b i j = 4*area P a b i*area P a b j := by
  unfold residual mark sq area
  ring

theorem map_residual {R F V : Type*} [CommRing R] [CommRing F]
    (rho : R →+* F) (D : V → V → R) (a b i j : V) :
    residual (fun u v => rho (D u v)) a b i j = rho (residual D a b i j) := by
  simp [residual,mark]

/-- Unlike a coordinate reduction, these minor identities require integrality
only of the distance table; no division by a potentially nonunit Gram pivot
is performed before specialization. -/
theorem specialized_minors {R F V : Type*} [CommRing R] [Field F]
    (f : R →+* ℝ) (inj : Function.Injective f) (rho : R →+* F)
    (D : V → V → R) (P : V → Fin 2 → ℝ)
    (metric : ∀ i j, f (D i j) = sq P i j) (a b : V) :
    let E : V → V → F := fun i j => rho (D i j)
    (∀ i, E i i = 0) ∧
    (∀ i j, residual E a b i j ^ 2 =
      residual E a b i i * residual E a b j j) ∧
    (∀ t i j, residual E a b i j * residual E a b t t =
      residual E a b i t * residual E a b j t) := by
  dsimp only
  have geom (i j : V) :
      f (residual D a b i j) = 4*area P a b i*area P a b j := by
    rw [← map_residual f D a b i j]
    simpa only [metric] using real_residual P a b i j
  have diag (i : V) : D i i = 0 := by
    apply inj
    rw [metric,map_zero]
    simp [sq]
  have pair (i j : V) : residual D a b i j ^ 2 =
      residual D a b i i * residual D a b j j := by
    apply inj
    simp only [map_pow,map_mul,geom]
    ring
  have mixed (t i j : V) : residual D a b i j * residual D a b t t =
      residual D a b i t * residual D a b j t := by
    apply inj
    simp only [map_mul,geom]
    ring
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [diag,map_zero]
  · intro i j
    simp only [map_residual, ← map_pow, ← map_mul, pair]
  · intro t i j
    simp only [map_residual, ← map_mul, mixed t i j]

/-- Symmetric residuals of rank at most one over an arbitrary field have
a weighted factor, including a zero-rank branch. No square root required. -/
theorem weighted_factor {F V : Type*} [Field F] (G : V → V → F)
    (pair : ∀ i j, G i j ^ 2 = G i i * G j j)
    (mixed : ∀ t i j, G i j * G t t = G i t * G j t) :
    ∃ c : F, ∃ y : V → F, ∀ i j, G i j = c*(y i*y j) := by
  classical
  by_cases hz : ∀ t, G t t = 0
  · refine ⟨0,fun _ => 0,?_⟩
    intro i j
    have h := pair i j
    rw [hz i,hz j,mul_zero,pow_two] at h
    have h0 : G i j = 0 := (mul_eq_zero.mp h).elim id id
    simp [h0]
  · push_neg at hz
    obtain ⟨t,ht⟩ := hz
    refine ⟨(G t t)⁻¹,fun i => G i t,?_⟩
    intro i j
    apply (mul_right_cancel₀ ht)
    rw [mixed t i j]
    field_simp [ht] <;> ring

/-- Reconstruction in the residue field, with no assumption that a Gram
pivot has a square root or has survived reduction. -/
theorem reconstruct {F V : Type*} [Field F] (E : V → V → F) (a b : V)
    (c : F) (Y : V → F) (diag : ∀ i, E i i = 0)
    (factor : ∀ i j, residual E a b i j = c*(Y i*Y j)) (i j : V) :
    (mark E a b i-mark E a b j)^2+c*(Y i-Y j)^2 = 4*E a b*E i j := by
  have hi := factor i i
  have hj := factor j j
  have hij := factor i j
  unfold residual at hi hj hij
  rw [diag i] at hi
  rw [diag j] at hj
  linear_combination 2*hij-hi-hj

/-- Direct odd-characteristic reduction of a real distance table into a
binary weighted model. A common nonzero scale preserves the coarsened
label partition; nonzero reduced off-diagonal labels give injectivity. -/
theorem specialize {R F V : Type*} [CommRing R] [Field F]
    (f : R →+* ℝ) (inj : Function.Injective f) (rho : R →+* F)
    (D : V → V → R) (P : V → Fin 2 → ℝ)
    (metric : ∀ i j, f (D i j) = sq P i j)
    (a b : V) (h4 : (4:F) ≠ 0) (anchor : rho (D a b) ≠ 0)
    (units : ∀ i j, i ≠ j → rho (D i j) ≠ 0) :
    ∃ c : F, ∃ X Y : V → F,
      Function.Injective (fun i => (X i,Y i)) ∧
      ∀ i j, (X i-X j)^2+c*(Y i-Y j)^2 =
        (4*rho (D a b))*rho (D i j) := by
  let E : V → V → F := fun i j => rho (D i j)
  obtain ⟨hd,hp,hm⟩ := specialized_minors f inj rho D P metric a b
  obtain ⟨c,Y,hY⟩ := weighted_factor (residual E a b) hp hm
  let X := mark E a b
  have h (i j : V) : (X i-X j)^2+c*(Y i-Y j)^2 =
      (4*rho (D a b))*rho (D i j) := reconstruct E a b c Y hd hY i j
  refine ⟨c,X,Y,?_,h⟩
  intro i j hij
  by_contra hn
  have hx := congrArg Prod.fst hij
  have hy := congrArg Prod.snd hij
  have he := h i j
  change X i = X j at hx
  change Y i = Y j at hy
  have hz : (4*rho (D a b))*rho (D i j) = 0 := by
    simpa [hx,hy] using he.symm
  exact (mul_ne_zero (mul_ne_zero h4 anchor) (units i j hn)) hz

/-- A coefficient in the squareclass of +1 gives the anisotropic-model
formula; a coefficient in the squareclass of -1 gives the split formula. -/
theorem square_chart {F : Type*} [CommRing F] (c s x y : F)
    (h : c=s^2) : x^2+c*y^2 = x^2+(s*y)^2 := by
  rw [h]
  ring

theorem negative_square_chart {F : Type*} [CommRing F] (c s x y : F)
    (h : c= -(s^2)) : x^2+c*y^2 = (x+s*y)*(x-s*y) := by
  rw [h]
  ring

/-- Four mutually equidistant vertices cannot have nonzero common norm
in characteristic three, even when the residue form is degenerate. -/
theorem four_equal_impossible {F V : Type*} [Field F]
    (E : V → V → F) (a b i j : V) (d : F) (h3 : (3:F)=0)
    (hd : d ≠ 0) (hab : E a b=d) (hai : E a i=d) (haj : E a j=d)
    (hbi : E b i=d) (hbj : E b j=d) (hij : E i j=d)
    (hii : E i i=0) (hjj : E j j=0)
    (pair : residual E a b i j ^ 2 =
      residual E a b i i * residual E a b j j) : False := by
  have hi : residual E a b i i = 0 := by
    unfold residual mark
    rw [hab,hai,hbi,hii]
    linear_combination d^2*h3
  have hj : residual E a b j j = 0 := by
    unfold residual mark
    rw [hab,haj,hbj,hjj]
    linear_combination d^2*h3
  have hij' : residual E a b i j = d^2 := by
    unfold residual mark
    rw [hab,hai,haj,hbi,hbj,hij]
    ring
  rw [hi,hj,hij',mul_zero] at pair
  exact (pow_ne_zero 2 (pow_ne_zero 2 hd)) pair

end W50.OddResidueTable

#print axioms W50.OddResidueTable.real_residual
#print axioms W50.OddResidueTable.map_residual
#print axioms W50.OddResidueTable.specialized_minors
#print axioms W50.OddResidueTable.weighted_factor
#print axioms W50.OddResidueTable.reconstruct
#print axioms W50.OddResidueTable.specialize
#print axioms W50.OddResidueTable.square_chart
#print axioms W50.OddResidueTable.negative_square_chart

#print axioms W50.OddResidueTable.four_equal_impossible
