import Mathlib

namespace Erdos132.AlgebraicLabelGram

noncomputable section

def sq {V : Type*} (P : V → Fin 2 → ℝ) (i j : V) : ℝ :=
  (P i 0-P j 0)^2+(P i 1-P j 1)^2

def mark {R V : Type*} [CommRing R] (D : V → V → R) (a b i : V) : R :=
  D a b + D a i - D b i

def gram {R V : Type*} [CommRing R] (D : V → V → R) (a b i j : V) : R :=
  2*D a b*(D a i+D a j-D i j)-mark D a b i*mark D a b j

def area {V : Type*} (P : V → Fin 2 → ℝ) (a b i : V) : ℝ :=
  (P b 0-P a 0)*(P i 1-P a 1)-(P b 1-P a 1)*(P i 0-P a 0)

/-- No normalized anchor or square root is required to derive the rank-one
Gram polynomial identity from a genuine real placement. -/
theorem gram_geometry {V : Type*} (P : V → Fin 2 → ℝ) (a b i j : V) :
    gram (sq P) a b i j = 4*area P a b i*area P a b j := by
  unfold gram mark sq area
  ring

/-- Recover the table with one positive common scaling using any outer-square
factor of the residual. The argument works before any division. -/
theorem reconstruct_scaled {R V : Type*} [CommRing R]
    (D : V → V → R) (a b : V) (Y : V → R)
    (diag : ∀ i, D i i = 0)
    (factor : ∀ i j, gram D a b i j = Y i*Y j) (i j : V) :
    (mark D a b i-mark D a b j)^2+(Y i-Y j)^2 = 4*D a b*D i j := by
  have hi := factor i i
  have hj := factor j j
  have hij := factor i j
  unfold gram at hi hj hij
  rw [diag i] at hi
  rw [diag j] at hj
  linear_combination 2*hij-hi-hj

/-- Algebraicity is preserved by a real square root of a nonnegative
algebraic label. This uses the exact power-descent lemma, not numerical
root extraction. -/
theorem algebraic_sqrt (x : ℝ) (hx : 0 ≤ x) (ha : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (Real.sqrt x) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rwa [Real.sq_sqrt hx]

/-- A table of real-algebraic labels satisfying the polynomial rank-one
criterion admits an EXACT real-algebraic placement, not only a similar
copy. The only guards are a positive anchor length and (in the
noncollinear case) one positive diagonal pivot. -/
theorem realize_table {V : Type*} (D : V → V → ℝ) (a b : V)
    (alg : ∀ i j, IsAlgebraic ℚ (D i j))
    (diag : ∀ i, D i i = 0) (hd : 0 < D a b)
    (cert : (∀ i j, gram D a b i j = 0) ∨
      ∃ t : V, 0 < gram D a b t t ∧
        ∀ i j, gram D a b i j*gram D a b t t =
          gram D a b i t*gram D a b j t) :
    ∃ Q : V → Fin 2 → ℝ, (∀ i k, IsAlgebraic ℚ (Q i k)) ∧
      ∀ i j, sq Q i j = D i j := by
  let L := algebraicClosure ℚ ℝ
  have hD (i j : V) : D i j ∈ L := mem_algebraicClosure_iff.mpr (alg i j)
  have h2 : (2 : ℝ) ∈ L := by
    simpa only [one_add_one_eq_two] using L.add_mem L.one_mem L.one_mem
  have h4 : (4 : ℝ) ∈ L := by
    convert L.mul_mem h2 h2 using 1 <;> norm_num
  have hM (i : V) : mark D a b i ∈ L :=
    L.sub_mem (L.add_mem (hD a b) (hD a i)) (hD b i)
  have hG (i j : V) : gram D a b i j ∈ L :=
    L.sub_mem
      (L.mul_mem (L.mul_mem h2 (hD a b))
        (L.sub_mem (L.add_mem (hD a i) (hD a j)) (hD i j)))
      (L.mul_mem (hM i) (hM j))
  have hfac : ∃ Y : V → ℝ, (∀ i, Y i ∈ L) ∧
      ∀ i j, gram D a b i j = Y i*Y j := by
    rcases cert with hz | ⟨t,ht,hm⟩
    · exact ⟨fun _ => 0, fun _ => L.zero_mem, by intro i j; simp [hz]⟩
    · let r := Real.sqrt (gram D a b t t)
      have hr : r^2 = gram D a b t t := Real.sq_sqrt ht.le
      have hn : r ≠ 0 := (Real.sqrt_pos.2 ht).ne'
      have hrL : r ∈ L := mem_algebraicClosure_iff.mpr
        (algebraic_sqrt _ ht.le (mem_algebraicClosure_iff.mp (hG t t)))
      refine ⟨fun i => gram D a b i t/r, fun i => L.div_mem (hG i t) hrL, ?_⟩
      intro i j
      calc
        gram D a b i j = (gram D a b i t*gram D a b j t)/r^2 :=
          (eq_div_iff (pow_ne_zero 2 hn)).mpr (by rw [hr]; exact hm i j)
        _ = (gram D a b i t/r)*(gram D a b j t/r) := by
          field_simp [hn] <;> ring
  obtain ⟨Y,hY,hfactor⟩ := hfac
  let s := Real.sqrt (4*D a b)
  have hs : s^2 = 4*D a b := Real.sq_sqrt (by positivity)
  have hsn : s ≠ 0 := (Real.sqrt_pos.2 (by positivity : 0 < 4*D a b)).ne'
  have hsL : s ∈ L := mem_algebraicClosure_iff.mpr
    (algebraic_sqrt _ (by positivity) (mem_algebraicClosure_iff.mp (L.mul_mem h4 (hD a b))))
  let Q : V → Fin 2 → ℝ := fun i k =>
    if k = 0 then mark D a b i/s else Y i/s
  refine ⟨Q, ?_, ?_⟩
  · intro i k
    apply mem_algebraicClosure_iff.mp
    change Q i k ∈ L
    unfold Q
    split
    · exact L.div_mem (hM i) hsL
    · exact L.div_mem (hY i) hsL
  · intro i j
    have h := reconstruct_scaled D a b Y diag hfactor i j
    have hscale : sq Q i j * s^2 =
        (mark D a b i-mark D a b j)^2+(Y i-Y j)^2 := by
      simp only [sq,Q,if_pos rfl,show (1:Fin 2) ≠ 0 by decide,if_false]
      field_simp [hsn] <;> ring
    apply mul_right_cancel₀ (pow_ne_zero 2 hsn)
    rw [hscale,h,hs]
    ring

/-- A finite coefficient-ring specialization need not extend to the
fraction field. All equality and minor relations descend through the
injective original evaluation, and then survive an arbitrary second
evaluation. Strict guards are needed only for the anchor and a single
Gram pivot (if any), besides the desired strict label comparisons.

The specialized table is realized exactly by algebraic real coordinates.
This is a separate endpoint from specialization of the original Cartesian
coordinate numerators. -/
theorem specialize_labels {R V : Type*} [CommRing R]
    (f g : R →+* ℝ) (inj : Function.Injective f)
    (D : V → V → R) (P : V → Fin 2 → ℝ) (a b : V)
    (metric : ∀ i j, f (D i j) = sq P i j)
    (alg : ∀ i j, IsAlgebraic ℚ (g (D i j)))
    (anchor : 0 < g (D a b))
    (pivot : ∀ i, 0 < f (gram D a b i i) → 0 < g (gram D a b i i))
    (order : ∀ i j k l, sq P i j < sq P k l → g (D i j) < g (D k l)) :
    ∃ Q : V → Fin 2 → ℝ, (∀ i k, IsAlgebraic ℚ (Q i k)) ∧
      (∀ i j, sq Q i j = g (D i j)) ∧
      (∀ i j k l, (sq Q i j < sq Q k l ↔ sq P i j < sq P k l) ∧
        (sq Q i j = sq Q k l ↔ sq P i j = sq P k l)) := by
  have geom (i j : V) : f (gram D a b i j) = 4*area P a b i*area P a b j := by
    simpa [gram,mark,metric] using (gram_geometry P a b i j)
  have d0 (i : V) : D i i = 0 := by
    apply inj
    rw [metric,map_zero]
    simp [sq]
  have minors (t i j : V) : gram D a b i j*gram D a b t t =
      gram D a b i t*gram D a b j t := by
    apply inj
    simp only [map_mul,geom]
    ring
  let E : V → V → ℝ := fun i j => g (D i j)
  have mapG (i j : V) : gram E a b i j = g (gram D a b i j) := by
    simp [E,gram,mark]
  have cert : (∀ i j, gram E a b i j = 0) ∨
      ∃ t : V, 0 < gram E a b t t ∧ ∀ i j,
        gram E a b i j*gram E a b t t = gram E a b i t*gram E a b j t := by
    by_cases hz : ∀ i, area P a b i = 0
    · left
      intro i j
      have z : gram D a b i j = 0 := by
        apply inj
        rw [geom,hz i,map_zero]
        ring
      rw [mapG,z,map_zero]
    · push_neg at hz
      obtain ⟨t,ht⟩ := hz
      have hpos : 0 < f (gram D a b t t) := by
        rw [geom]
        nlinarith [sq_pos_of_ne_zero ht]
      right
      refine ⟨t, by rw [mapG]; exact pivot t hpos, ?_⟩
      intro i j
      simp only [mapG, ← map_mul, minors t i j]
  obtain ⟨Q,hQ,hmetric⟩ := realize_table E a b alg
    (fun i => by simp [E,d0 i]) anchor cert
  have eqF (i j k l : V) (h : sq P i j = sq P k l) : E i j = E k l := by
    have e : D i j = D k l := inj (by rw [metric,metric,h])
    exact congrArg g e
  refine ⟨Q,hQ,hmetric,?_⟩
  intro i j k l
  rw [hmetric,hmetric]
  constructor
  · refine ⟨?_,order i j k l⟩
    intro h
    rcases lt_trichotomy (sq P i j) (sq P k l) with hl | he | hg
    · exact hl
    · exact False.elim ((ne_of_lt h) (eqF i j k l he))
    · exact False.elim ((not_lt_of_ge (order k l i j hg).le) h)
  · refine ⟨?_,eqF i j k l⟩
    intro h
    rcases lt_trichotomy (sq P i j) (sq P k l) with hl | he | hg
    · exact False.elim ((ne_of_lt (order i j k l hl)) h)
    · exact he
    · exact False.elim ((ne_of_lt (order k l i j hg)) h.symm)

end
end Erdos132.AlgebraicLabelGram

#print axioms Erdos132.AlgebraicLabelGram.gram_geometry
#print axioms Erdos132.AlgebraicLabelGram.reconstruct_scaled
#print axioms Erdos132.AlgebraicLabelGram.algebraic_sqrt
#print axioms Erdos132.AlgebraicLabelGram.realize_table
#print axioms Erdos132.AlgebraicLabelGram.specialize_labels
