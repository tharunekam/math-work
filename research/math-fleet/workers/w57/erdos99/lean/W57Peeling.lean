import OMAReductions.R_Erdos99_erdos_99_R2

open Set Metric EuclideanGeometry
open scoped BigOperators InnerProductSpace

namespace W57.Peeling

/-- On a finite ordered family, an arbitrarily small directional margin
at an earlier block can dominate the fixed coefficient of the later block. -/
theorem ordered_scalings {E : Type*} [Fintype E] {n : ℕ}
    (earlier later : E → Fin n) (a b : E → ℝ)
    (horder : ∀ e, earlier e < later e) (hneg : ∀ e, a e < 0) :
    ∃ scale : Fin n → ℝ, (∀ i, 0 < scale i) ∧
      ∀ e, scale (earlier e) * a e < scale (later e) * b e := by
  classical
  let cost (e : E) := |b e| / (-a e)
  let base := (∑ e : E, cost e) + 2
  have hc (e : E) : 0 ≤ cost e := div_nonneg (abs_nonneg _) (neg_nonneg.mpr (hneg e).le)
  have hsum : 0 ≤ ∑ e : E, cost e := Finset.sum_nonneg (fun e _ => hc e)
  have hbase : 1 ≤ base := by dsimp [base]; linarith
  have hpositive : 0 < base := by linarith
  have hstep (e : E) : base * a e < b e := by
    have hle : cost e ≤ ∑ f : E, cost f :=
      Finset.single_le_sum (fun f _ => hc f) (Finset.mem_univ e)
    have hlt : |b e| / (-a e) < base := by change cost e < base; dsimp [base]; linarith
    have ha := (div_lt_iff₀ (neg_pos.mpr (hneg e))).mp hlt
    have hb := neg_abs_le (b e)
    linarith
  let scale (i : Fin n) := base ^ (n-i.val)
  have hs (i : Fin n) : 0 < scale i := pow_pos hpositive _
  refine ⟨scale, hs, ?_⟩
  intro e
  have hgap : n-(later e).val+1 ≤ n-(earlier e).val := by
    have ho : (earlier e).val < (later e).val := horder e
    have hn := (later e).isLt
    omega
  have hpow : scale (later e) * base ≤ scale (earlier e) := by
    simpa only [scale, pow_succ] using pow_le_pow_right₀ hbase hgap
  calc
    scale (earlier e) * a e ≤ (scale (later e) * base) * a e :=
      mul_le_mul_of_nonpos_right hpow (hneg e).le
    _ = scale (later e) * (base * a e) := mul_assoc _ _ _
    _ < scale (later e) * b e := mul_lt_mul_of_pos_left (hstep e) (hs _)

/-- Conditional form of the planar component argument. The rank is constant
on unit contacts, and directions separate each earlier block's diameter
endpoints from their later neighbors. Then some diameter edge has equal ranks. -/
theorem diameter_within_rank {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun T : Finset ℝ² => diam (T : Set ℝ²))
      {T : Finset ℝ² | T.card = A.card ∧ Erdos99.HasMinDist1 T} A)
    {n : ℕ} (rank : ℝ² → Fin n) (dir : Fin n → ℝ²)
    (hcontact : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → rank p = rank q)
    (hdir : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      rank p < rank q → ⟪p-q, dir (rank p)⟫_ℝ < 0) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) ∧ rank p = rank q := by
  classical
  let E := {z : ↥A × ↥A // dist z.1.val z.2.val = diam (A : Set ℝ²) ∧
    rank z.1.val < rank z.2.val}
  let i (e : E) := rank e.val.1.val
  let j (e : E) := rank e.val.2.val
  let a (e : E) := ⟪e.val.1.val-e.val.2.val, dir (i e)⟫_ℝ
  let b (e : E) := ⟪e.val.1.val-e.val.2.val, dir (j e)⟫_ℝ
  have ho (e : E) : i e < j e := e.property.2
  have hn (e : E) : a e < 0 :=
    hdir _ e.val.1.property _ e.val.2.property e.property.1 e.property.2
  obtain ⟨scale, _, hscaled⟩ := ordered_scalings i j a b ho hn
  let v (p : ℝ²) := scale (rank p) • dir (rank p)
  have hcontract (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A)
      (hd : dist p q = diam (A : Set ℝ²)) (hlt : rank p < rank q) :
      ⟪p-q, v p-v q⟫_ℝ < 0 := by
    let e : E := ⟨(⟨p,hp⟩,⟨q,hq⟩),hd,hlt⟩
    rw [inner_sub_right]
    apply sub_neg.mpr
    simpa only [v, inner_smul_right] using hscaled e
  obtain ⟨p,hp,q,hq,hd,hvel⟩ :=
    OMA.R_Erdos99_erdos_99_R2.no_contracting_velocity hA hmin v (by
      intro x hx y hy hxy
      have he : v x = v y := by simp only [v, hcontact x hx y hy hxy]
      simp [he])
  refine ⟨p,hp,q,hq,hd, ?_⟩
  rcases lt_trichotomy (rank p) (rank q) with h | h | h
  · exact False.elim ((not_lt_of_ge hvel) (hcontract p hp q hq hd h))
  · exact h
  · have hback := hcontract q hq p hp (by rwa [dist_comm]) h
    rw [show q-p = -(p-q) by abel, show v q-v p = -(v p-v q) by abel,
      inner_neg_left, inner_neg_right, neg_neg] at hback
    exact False.elim ((not_lt_of_ge hvel) hback)

end W57.Peeling

#print axioms W57.Peeling.ordered_scalings
#print axioms W57.Peeling.diameter_within_rank
