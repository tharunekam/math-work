import Mathlib

namespace Erdos132.WeightedTableSpecialization

noncomputable section

def sq {V : Type*} (P : V → Fin 2 → ℝ) (i j : V) : ℝ :=
  (P i 0 - P j 0)^2 + (P i 1 - P j 1)^2

def mark {R V : Type*} [CommRing R] (d : R) (D : V → V → R) (a b i : V) : R :=
  d + D a i - D b i

def residual {R V : Type*} [CommRing R] (d : R) (D : V → V → R)
    (a b i j : V) : R :=
  2*d*(D a i + D a j - D i j) - mark d D a b i * mark d D a b j

/-- Division-free normalization: reconstruct the squared-distance table up
to its common factor 4d, using only an outer product of the Gram residual.
The form weight need not be a square in the coefficient field. -/
theorem reconstruct {R V : Type*} [CommRing R]
    (d : R) (D : V → V → R) (a b : V) (c : R) (Y : V → R)
    (hdiag : ∀ i, D i i = 0)
    (hfac : ∀ i j, residual d D a b i j = c * (Y i * Y j)) (i j : V) :
    (mark d D a b i - mark d D a b j)^2 + c * (Y i - Y j)^2 =
      4*d*D i j := by
  have hi := hfac i i
  have hj := hfac j j
  have hij := hfac i j
  unfold residual at hi hj hij
  rw [hdiag i] at hi
  rw [hdiag j] at hj
  linear_combination 2*hij-hi-hj

/-- All finite strict guards survive a common rational specialization.
The family consists of ring homomorphisms on the coefficient ring, never
a putative specialization homomorphism on an entire rational function field. -/
theorem dense_guards {R X T : Type*} [CommRing R] [PseudoMetricSpace X]
    (ρ : X → R →+* ℝ) (ψ : T → R →+* ℚ) (φ : T → X)
    (dense : DenseRange φ) (hρ : ∀ r, Continuous (fun x => ρ x r))
    (compat : ∀ t r, ρ (φ t) r = (ψ t r : ℝ))
    (s : Finset R) (a : X) (pos : ∀ r ∈ s, 0 < ρ a r) :
    ∃ t : T, ∀ r ∈ s, 0 < ψ t r := by
  classical
  have ball : ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, dist x a < δ →
      ∀ r ∈ s, 0 < ρ x r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert r s hr ih =>
      obtain ⟨δ, hδ, hball⟩ := ih (fun u hu => pos u (Finset.mem_insert_of_mem hu))
      have hp := pos r (Finset.mem_insert_self r s)
      obtain ⟨ε, hε, hclose⟩ := Metric.continuousAt_iff.mp
        (hρ r).continuousAt (ρ a r) hp
      refine ⟨min δ ε, lt_min hδ hε, ?_⟩
      intro x hx u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · have h := hclose (hx.trans_le (min_le_right _ _))
        rw [Real.dist_eq] at h
        linarith [(abs_lt.mp h).1]
      · exact hball x (hx.trans_le (min_le_left _ _)) u hu
  obtain ⟨δ,hδ,hball⟩ := ball
  obtain ⟨t,ht⟩ := dense.exists_dist_lt a hδ
  refine ⟨t, ?_⟩
  intro r hr
  have h := hball (φ t) (by rw [dist_comm]; exact ht) r hr
  rw [compat] at h
  exact_mod_cast h

/-- The denominator-cleared squared-distance table of a normalized real
configuration can be specialized directly into a rational positive weighted
plane whenever the table is represented by an injectively evaluated
continuous coefficient ring with dense rational evaluations.

Only table labels and the positive pivot need specialization. No primitive
element for the original Cartesian coordinate field is required. The
result preserves the full ordered/equality profile, including zero. -/
theorem realize_weighted {R X T V : Type*} [CommRing R] [PseudoMetricSpace X]
    [Fintype V] (ρ : X → R →+* ℝ) (ψ : T → R →+* ℚ) (φ : T → X)
    (dense : DenseRange φ) (hρ : ∀ r, Continuous (fun x => ρ x r))
    (compat : ∀ t r, ρ (φ t) r = (ψ t r : ℝ))
    (u : X) (inj : Function.Injective (ρ u)) (d : R) (hd : 0 < ρ u d)
    (D : V → V → R) (a b : V) (P : V → Fin 2 → ℝ)
    (ha0 : P a 0 = 0) (ha1 : P a 1 = 0)
    (hb0 : P b 0 = 1) (hb1 : P b 1 = 0)
    (metric : ∀ i j, ρ u (D i j) = ρ u d * sq P i j) :
    ∃ c : ℚ, 0 < c ∧ ∃ X Y : V → ℚ,
      ∀ i j k l,
        let L := (X i-X j)^2+c*(Y i-Y j)^2
        let M := (X k-X l)^2+c*(Y k-Y l)^2
        (L < M ↔ sq P i j < sq P k l) ∧
        (L = M ↔ sq P i j = sq P k l) := by
  classical
  let G := residual d D a b
  have hx (i : V) : ρ u (mark d D a b i) = 2*ρ u d*P i 0 := by
    simp only [mark,map_add,map_sub,metric,sq,ha0,ha1,hb0,hb1]
    ring
  have hg (i j : V) : ρ u (G i j) =
      (2*ρ u d*P i 1)*(2*ρ u d*P j 1) := by
    simp [G,residual,hx,metric,sq,ha0,ha1] <;> ring
  have hdiag (i : V) : D i i = 0 := by
    apply inj
    rw [map_zero,metric]
    simp [sq]
  have mixed (t i j : V) : G i j * G t t = G i t * G j t := by
    apply inj
    simp only [map_mul,hg]
    ring
  let s : Finset R :=
    (insert d ((Finset.univ : Finset V).image (fun i => G i i) ∪
      (Finset.univ : Finset ((V × V) × (V × V))).image
        (fun e => D e.2.1 e.2.2 - D e.1.1 e.1.2))).filter
      (fun r => 0 < ρ u r)
  obtain ⟨q,hq⟩ := dense_guards ρ ψ φ dense hρ compat s u
    (fun r hr => (Finset.mem_filter.mp hr).2)
  let v := ψ q
  have dpos : 0 < v d := hq d (Finset.mem_filter.mpr ⟨by simp,hd⟩)
  have gpos (i : V) (h : 0 < ρ u (G i i)) : 0 < v (G i i) := by
    apply hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),h⟩
  have strict (i j k l : V) (h : sq P i j < sq P k l) :
      v (D i j) < v (D k l) := by
    have hg' : 0 < ρ u (D k l-D i j) := by
      rw [map_sub,metric,metric]
      exact sub_pos.mpr (mul_lt_mul_of_pos_left h hd)
    have hq' : 0 < v (D k l-D i j) := by
      apply hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨((i,j),(k,l)),Finset.mem_univ _,rfl⟩)),hg'⟩
    rw [map_sub] at hq'
    exact sub_pos.mp hq'
  have equal (i j k l : V) (h : sq P i j = sq P k l) :
      v (D i j) = v (D k l) := by
    apply congrArg v
    apply inj
    rw [metric,metric,h]
  have factor : ∃ c : ℚ, 0 < c ∧ ∃ Y : V → ℚ,
      ∀ i j, v (G i j) = c * (Y i * Y j) := by
    by_cases hz : ∀ i, G i i = 0
    · have allzero (i j : V) : G i j = 0 := by
        have h : ρ u (G i i) = 0 := by rw [hz i,map_zero]
        rw [hg] at h
        have h0 : 2*ρ u d*P i 1 = 0 := (mul_eq_zero.mp h).elim id id
        apply inj
        rw [map_zero,hg,h0,zero_mul]
      exact ⟨1,zero_lt_one,fun _ => 0,by intro i j; simp [allzero]⟩
    · push_neg at hz
      obtain ⟨t,ht⟩ := hz
      have hn : ρ u (G t t) ≠ 0 := by
        intro he
        exact ht (inj (he.trans (map_zero (ρ u)).symm))
      have hp : 0 < ρ u (G t t) := by
        apply lt_of_le_of_ne _ (Ne.symm hn)
        rw [hg]
        exact mul_self_nonneg _
      have hv := gpos t hp
      refine ⟨(v (G t t))⁻¹,inv_pos.mpr hv,fun i => v (G i t),?_⟩
      intro i j
      have he := congrArg v (mixed t i j)
      simp only [map_mul] at he
      calc
        v (G i j) = (v (G i t)*v (G j t))/(v (G t t)) :=
          (eq_div_iff hv.ne').mpr he
        _ = (v (G t t))⁻¹ * (v (G i t)*v (G j t)) := by
          rw [div_eq_mul_inv]
          ring
  obtain ⟨c,hc,Y,hY⟩ := factor
  let Dq : V → V → ℚ := fun i j => v (D i j)
  let Xq : V → ℚ := mark (v d) Dq a b
  have hr (i j : V) : residual (v d) Dq a b i j = v (G i j) := by
    simp [G,residual,mark,Dq]
  have hqdiag (i : V) : Dq i i = 0 := by simp [Dq,hdiag]
  have hqfac (i j : V) : residual (v d) Dq a b i j = c*(Y i*Y j) :=
    (hr i j).trans (hY i j)
  have formula (i j : V) : (Xq i-Xq j)^2+c*(Y i-Y j)^2 =
      4*v d*v (D i j) :=
    reconstruct (v d) Dq a b c Y hqdiag hqfac i j
  have scale : 0 < (4:ℚ)*v d := mul_pos (by norm_num) dpos
  have forward (i j k l : V) (h : sq P i j < sq P k l) :
      (Xq i-Xq j)^2+c*(Y i-Y j)^2 < (Xq k-Xq l)^2+c*(Y k-Y l)^2 := by
    rw [formula,formula]
    exact mul_lt_mul_of_pos_left (strict i j k l h) scale
  have eqforward (i j k l : V) (h : sq P i j = sq P k l) :
      (Xq i-Xq j)^2+c*(Y i-Y j)^2 = (Xq k-Xq l)^2+c*(Y k-Y l)^2 := by
    rw [formula,formula,equal i j k l h]
  refine ⟨c,hc,Xq,Y,?_⟩
  intro i j k l
  dsimp only
  refine ⟨⟨?_,forward i j k l⟩,⟨?_,eqforward i j k l⟩⟩
  · intro h
    rcases lt_trichotomy (sq P i j) (sq P k l) with hlt | heq | hgt
    · exact hlt
    · exact False.elim ((ne_of_lt h) (eqforward i j k l heq))
    · exact False.elim ((not_lt_of_ge (forward k l i j hgt).le) h)
  · intro h
    rcases lt_trichotomy (sq P i j) (sq P k l) with hlt | heq | hgt
    · exact False.elim ((ne_of_lt (forward i j k l hlt)) h)
    · exact heq
    · exact False.elim ((ne_of_lt (forward k l i j hgt)) h.symm)

/-- A positive rational weighted model gives real coordinates in one
quadratic extension of the rationals, with exactly the weighted labels. -/
theorem real_model {V : Type*} (c : ℚ) (hc : 0 < c) (X Y : V → ℚ) :
    ∃ Q : V → Fin 2 → ℝ, ∀ i j,
      sq Q i j = (((X i-X j)^2+c*(Y i-Y j)^2 : ℚ) : ℝ) := by
  have hp : 0 < (c : ℝ) := by exact_mod_cast hc
  refine ⟨fun i k => if k = 0 then (X i : ℝ) else Real.sqrt (c : ℝ)*(Y i : ℝ),?_⟩
  intro i j
  simp only [sq,if_pos rfl,show (1:Fin 2) ≠ 0 by decide,if_false,
    Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow]
  calc
    ((X i:ℝ)-(X j:ℝ))^2+(Real.sqrt (c:ℝ)*(Y i:ℝ)-Real.sqrt (c:ℝ)*(Y j:ℝ))^2 =
      ((X i:ℝ)-(X j:ℝ))^2+(Real.sqrt (c:ℝ))^2*((Y i:ℝ)-(Y j:ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hp.le]

end
end Erdos132.WeightedTableSpecialization

#print axioms Erdos132.WeightedTableSpecialization.reconstruct
#print axioms Erdos132.WeightedTableSpecialization.dense_guards
#print axioms Erdos132.WeightedTableSpecialization.realize_weighted
#print axioms Erdos132.WeightedTableSpecialization.real_model
