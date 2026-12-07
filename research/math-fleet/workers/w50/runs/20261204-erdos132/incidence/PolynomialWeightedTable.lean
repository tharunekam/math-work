import WeightedTableSpecialization

namespace Erdos132.PolynomialWeightedTable

open Finset WeightedTableSpecialization

noncomputable section

abbrev Poly (σ : Type*) := MvPolynomial σ ℚ

def evalReal {σ : Type*} (a : σ → ℝ) : Poly σ →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) a

/-- Continuity and rational compatibility of evaluation on the actual
coefficient ring. These are also used in the separate simple-root strand. -/
theorem eval_continuous {σ : Type*} (p : Poly σ) :
    Continuous (fun a : σ → ℝ => evalReal a p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [evalReal,MvPolynomial.eval₂Hom_C] using
      (continuous_const : Continuous (fun _ : σ → ℝ => (a : ℝ)))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul,evalReal,MvPolynomial.eval₂Hom_X'] using
      hp.mul (continuous_apply i)

theorem eval_rational {σ : Type*} (q : σ → ℚ) (p : Poly σ) :
    evalReal (fun i => (q i : ℝ)) p = (MvPolynomial.eval q p : ℝ) := by
  change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (fun i => (q i : ℝ)) p =
    algebraMap ℚ ℝ (MvPolynomial.eval₂Hom (RingHom.id ℚ) q p)
  simp only [MvPolynomial.map_eval₂Hom,RingHom.comp_id]

theorem rational_tuple_dense (σ : Type*) [Fintype σ] :
    DenseRange (fun q : σ → ℚ => fun i => (q i : ℝ)) := by
  classical
  apply Metric.denseRange_iff.mpr
  intro x r hr
  have h : ∀ i : σ, ∃ q : ℚ, dist (x i) (q : ℝ) < r := by
    intro i
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn
      (show x i-r < x i+r by linarith)
    refine ⟨q,?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  choose q hq using h
  exact ⟨q,(dist_pi_lt_iff hr).mpr hq⟩

/-- One positive polynomial scale clears every individually represented
squared-distance label. Squaring the product of denominators avoids any
sign assumption on those denominators. -/
theorem clear_labels {R V : Type*} [CommRing R] [Fintype V]
    (ev : R →+* ℝ) (L : V → V → ℝ)
    (member : ∀ i j, ∃ N B : R, ev B ≠ 0 ∧ ev N = ev B * L i j) :
    ∃ d : R, 0 < ev d ∧ ∃ D : V → V → R, ∀ i j, ev (D i j) = ev d * L i j := by
  classical
  have pick (e : V × V) : ∃ N B : R, ev B ≠ 0 ∧ ev N = ev B * L e.1 e.2 :=
    member e.1 e.2
  choose N B hn hN using pick
  let T : R := ∏ e : V × V, B e
  have hT : ev T ≠ 0 := by
    simp only [T,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun e _ => hn e)
  have dvd (e : V × V) : B e ∣ T := dvd_prod_of_mem B (mem_univ e)
  let C (e : V × V) : R := (dvd e).choose
  have hC (e : V × V) : T = B e * C e := (dvd e).choose_spec
  have hprod (e : V × V) : ev T = ev (B e) * ev (C e) := by
    have h := congrArg ev (hC e)
    simpa only [map_mul] using h
  refine ⟨T^2,by rw [map_pow]; exact sq_pos_of_ne_zero hT,
    fun i j => T * C (i,j) * N (i,j),?_⟩
  intro i j
  calc
    ev (T*C (i,j)*N (i,j)) =
        ev T*(ev (B (i,j))*ev (C (i,j)))*L i j := by
          simp only [map_mul,hN]
          ring
    _ = ev (T^2)*L i j := by rw [← hprod (i,j),map_pow]; ring

/-- If the squared-distance labels, after fixing two anchors, lie in a
purely transcendental rational function field, every ordered profile is
realizable by rational marks in a positive rational weighted plane.
The original coordinates themselves may require an algebraic extension
of the label field. -/
theorem realize_fraction_labels {σ V : Type*} [Fintype σ] [Fintype V]
    (u : σ → ℝ) (inj : Function.Injective (evalReal u))
    (P : V → Fin 2 → ℝ) (a b : V)
    (ha0 : P a 0 = 0) (ha1 : P a 1 = 0)
    (hb0 : P b 0 = 1) (hb1 : P b 1 = 0)
    (member : ∀ i j, ∃ N B : Poly σ, evalReal u B ≠ 0 ∧
      evalReal u N = evalReal u B * sq P i j) :
    ∃ c : ℚ, 0 < c ∧ ∃ X Y : V → ℚ, ∀ i j k l,
      let L := (X i-X j)^2+c*(Y i-Y j)^2
      let M := (X k-X l)^2+c*(Y k-Y l)^2
      (L < M ↔ sq P i j < sq P k l) ∧
      (L = M ↔ sq P i j = sq P k l) := by
  obtain ⟨d,hd,D,hD⟩ := clear_labels (evalReal u) (sq P) member
  exact realize_weighted evalReal MvPolynomial.eval
    (fun q : σ → ℚ => fun i => (q i : ℝ))
    (rational_tuple_dense σ) eval_continuous eval_rational u inj d hd
    D a b P ha0 ha1 hb0 hb1 hD

/-- An ordinary real realization of the same profile using a single
positive rational square-root weight shared by all sites. -/
theorem realize_fraction_labels_real {σ V : Type*} [Fintype σ] [Fintype V]
    (u : σ → ℝ) (inj : Function.Injective (evalReal u))
    (P : V → Fin 2 → ℝ) (a b : V)
    (ha0 : P a 0 = 0) (ha1 : P a 1 = 0)
    (hb0 : P b 0 = 1) (hb1 : P b 1 = 0)
    (member : ∀ i j, ∃ N B : Poly σ, evalReal u B ≠ 0 ∧
      evalReal u N = evalReal u B * sq P i j) :
    ∃ c : ℚ, 0 < c ∧ ∃ X Y : V → ℚ, ∃ Q : V → Fin 2 → ℝ,
      (∀ i j, sq Q i j = (((X i-X j)^2+c*(Y i-Y j)^2 : ℚ) : ℝ)) ∧
      (∀ i j k l, (sq Q i j < sq Q k l ↔ sq P i j < sq P k l) ∧
        (sq Q i j = sq Q k l ↔ sq P i j = sq P k l)) := by
  obtain ⟨c,hc,X,Y,hprofile⟩ :=
    realize_fraction_labels u inj P a b ha0 ha1 hb0 hb1 member
  obtain ⟨Q,hQ⟩ := real_model c hc X Y
  refine ⟨c,hc,X,Y,Q,hQ,?_⟩
  intro i j k l
  rw [hQ,hQ]
  have h := hprofile i j k l
  dsimp only at h
  exact ⟨(by exact_mod_cast h.1),(by exact_mod_cast h.2)⟩

end
end Erdos132.PolynomialWeightedTable

#print axioms Erdos132.PolynomialWeightedTable.eval_continuous
#print axioms Erdos132.PolynomialWeightedTable.eval_rational
#print axioms Erdos132.PolynomialWeightedTable.rational_tuple_dense
#print axioms Erdos132.PolynomialWeightedTable.clear_labels
#print axioms Erdos132.PolynomialWeightedTable.realize_fraction_labels
#print axioms Erdos132.PolynomialWeightedTable.realize_fraction_labels_real
