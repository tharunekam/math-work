import W390Approximation
import W390LandmarkParameters

namespace W390Approximation

open W390AnchorBlocks

/-- Finite averaging with both anchor samples constrained to avoid the same
exceptional vertices. A union bound loses at most half the sample mass. -/
theorem choose_good_samples {n k l : ℕ} (hn : 0 < n) (B : Finset (Fin n))
    (hrare : 2*(k+l)*B.card ≤ n) (cost : (Fin k → Fin n) → (Fin l → Fin n) → ℕ)
    (budget : ℝ) (hb : 0 ≤ budget)
    (hcost : ((∑ s, ∑ t, cost s t : ℕ) : ℝ) ≤ (n : ℝ)^(k+l) * budget / 2) :
    ∃ s : Fin k → Fin n, ∃ t : Fin l → Fin n, (∀ i, s i ∉ B) ∧ (∀ j, t j ∉ B) ∧
      (cost s t : ℝ) ≤ budget := by
  classical
  let G := Finset.univ \ B
  let S := Fintype.piFinset (fun _ : Fin k => G)
  let T := Fintype.piFinset (fun _ : Fin l => G)
  let X := S ×ˢ T
  have hg : G.card = n-B.card := by
    rw [show G = Finset.univ \ B from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hc : X.card = (n-B.card)^(k+l) := by
    simp only [X, S, T, Finset.card_product, Fintype.card_piFinset_const, hg, pow_add]
  have mass : n^(k+l) ≤ 2*X.card := by
    rw [hc]
    exact W390Landmark.half_avoids n B.card (k+l) (by simpa using Finset.card_le_univ B) hrare
  have hx : X.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : 0 < n^(k+l) := Nat.pow_pos hn
    omega
  have hr : (n : ℝ)^(k+l) ≤ 2*(X.card : ℝ) := by exact_mod_cast mass
  by_contra! hnone
  have strict (p) (hp : p ∈ X) : budget < (cost p.1 p.2 : ℝ) := by
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hp
    have hs' : ∀ i, p.1 i ∉ B := fun i => (Finset.mem_sdiff.mp ((Fintype.mem_piFinset.mp hs) i)).2
    have ht' : ∀ j, p.2 j ∉ B := fun j => (Finset.mem_sdiff.mp ((Fintype.mem_piFinset.mp ht) j)).2
    exact hnone p.1 p.2 hs' ht'
  have hslt : (∑ _p ∈ X, budget) < ∑ p ∈ X, (cost p.1 p.2 : ℝ) :=
    Finset.sum_lt_sum (fun p hp => (strict p hp).le) (by
      obtain ⟨p, hp⟩ := hx
      exact ⟨p, hp, strict p hp⟩)
  have full : (∑ p ∈ X, (cost p.1 p.2 : ℝ)) ≤ ((∑ s, ∑ t, cost s t : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ p : (Fin k → Fin n) × (Fin l → Fin n), (cost p.1 p.2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) (fun _ _ _ => by positivity)
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [Nat.cast_sum]
  simp only [Finset.sum_const, nsmul_eq_mul] at hslt
  have scale := mul_le_mul_of_nonneg_right hr hb
  linarith only [hslt, full, hcost, scale]

private theorem color_swap {n : ℕ} (G : Finset (Finset (Fin n))) (a b c : Fin n) :
    W390Quartets.color G a b c = W390Quartets.color G a c b := by
  have eq : ({a,b,c} : Finset (Fin n)) = {a,c,b} := by ext x; simp [or_comm]
  simp only [W390Quartets.color, eq]

private theorem row_color {n : ℕ} (G : Finset (Finset (Fin n))) (p a b : Fin n) :
    decide (b ∈ W390Packing.pivotRows G p a) = W390Quartets.color G a b p := by
  have eq : ({p,a,b} : Finset (Fin n)) = {a,b,p} := by ext x; simp [or_comm, or_left_comm]
  have reorder : W390Quartets.color G p a b = W390Quartets.color G a b p := by
    simp only [W390Quartets.color, eq]
  have link_color : W390LinkVC.link (W390FaceLaw.bit G) p a b = W390Quartets.color G a b p := by
    unfold W390LinkVC.link
    rw [← W390Quartets.color_bit G p a b, reorder]
    cases W390Quartets.color G a b p <;> rfl
  have membership : b ∈ W390Packing.pivotRows G p a ↔ W390Quartets.color G a b p = true := by
    rw [← link_color]
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  by_cases hb : b ∈ W390Packing.pivotRows G p a
  · simp [hb, membership.mp hb]
  · have absent : W390Quartets.color G a b p ≠ true := fun h => hb (membership.mpr h)
    cases hc : W390Quartets.color G a b p with
    | false => simp [hb]
    | true => exact (absent hc).elim

/-- Once scalar parameters put the total expected error and the exceptional
anchor set below their budgets, one common bounded labeling suffices. -/
theorem finite_approximation {n k l m d L : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (B : Finset (Fin n)) (hrare : 2*(k+l)*B.card ≤ n)
    (hcovers : ∀ p ∉ B, ∃ C : Finset (Fin n), C.card ≤ m ∧
      (W390Packing.uncovered (W390Packing.pivotRows G p) d C).card ≤ L)
    (ε : ℝ) (hε : 0 < ε)
    (hexp : ((∑ s : Fin k → Fin n, ∑ t : Fin l → Fin n,
      tripleError (W390Quartets.color G) (sampledRule (W390Quartets.color G) false s t) : ℕ) : ℝ) ≤
      (n : ℝ)^(k+l) * (ε/2 * (n : ℝ)^3) / 2)
    (hblock : ((n^2*(3*k+l)*(d+L) : ℕ) : ℝ) ≤ ε/2*(n : ℝ)^3) :
    ∃ c : Fin n → Fin (Fintype.card (AnchorLabel k l m)),
      ∃ U : Fin (Fintype.card (AnchorLabel k l m)) → Fin (Fintype.card (AnchorLabel k l m)) →
        Fin (Fintype.card (AnchorLabel k l m)) → Bool,
        (tripleError (W390Quartets.color G) (fun a b d => U (c a) (c b) (c d)) : ℝ) ≤ ε*(n : ℝ)^3 := by
  classical
  let e := W390Quartets.color G
  obtain ⟨s, t, hs, ht, cheap⟩ := choose_good_samples hn B hrare
    (fun s t => tripleError e (sampledRule e false s t)) (ε/2*(n : ℝ)^3) (by positivity) hexp
  obtain ⟨lab, hmodel⟩ := bounded_vertex_predictor false
    (fun i => W390Packing.pivotRows G (s i)) (fun j => W390Packing.pivotRows G (t j))
    (fun j i x => e x (t j) (s i)) (fun i => hcovers _ (hs i)) (fun j => hcovers _ (ht j))
  simp only [row_color] at hmodel
  change tripleError (sampledRule e false s t)
    (fun a b c => vertexRule false (lab a) (lab b) (lab c)) ≤ _ at hmodel
  obtain ⟨c,U,heq⟩ := reindex lab (vertexRule false) e
  refine ⟨c,U, ?_⟩
  rw [heq]
  have tri := triple_triangle e (sampledRule e false s t) (fun a b d => vertexRule false (lab a) (lab b) (lab d))
  have tri' := (Nat.cast_le (α := ℝ)).mpr tri
  have hmodel' := (Nat.cast_le (α := ℝ)).mpr hmodel
  push_cast at tri' hmodel' hblock
  dsimp only [e] at *
  linarith only [tri', hmodel', hblock, cheap]

private theorem error_scaled {n r k l S D : ℕ} (hn : 0 < n) (hr : r ≤ n) (hk : 0 < k) (δ : ℝ)
    (hD : (D : ℝ) ≤ 256 * δ * (n : ℝ)^4)
    (h : (l+1)*S ≤ (l+1)*n^l*(k*n^(k-1)*D) +
      n^2*(((l+1)*4*r+n)*n^l*n^k + ((l+1)*2*n^l)*(n*(n-r)^k))) :
    (S : ℝ) ≤ (n : ℝ)^(k+l) * (n : ℝ)^3 *
      (256*(k : ℝ)*δ + 4*(r : ℝ)/(n : ℝ) + 1/((l : ℝ)+1) +
        2*(1-(r : ℝ)/(n : ℝ))^k) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j+1 := ⟨k-1, by omega⟩
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have lpos : 0 < (l : ℝ)+1 := by positivity
  have re : (((l+1)*S : ℕ) : ℝ) ≤
      (((l+1)*n^l*((j+1)*n^(j+1-1)*D) +
        n^2*(((l+1)*4*r+n)*n^l*n^(j+1) + ((l+1)*2*n^l)*(n*(n-r)^(j+1))) : ℕ) : ℝ) := by
    exact_mod_cast h
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat, Nat.cast_sub hr] at re
  apply le_of_mul_le_mul_left _ lpos
  calc
    _ ≤ _ := re
    _ ≤ ((l : ℝ)+1)*(n : ℝ)^l*(((j : ℝ)+1)*(n : ℝ)^j*(256*δ*(n : ℝ)^4)) +
        (n : ℝ)^2*((((l : ℝ)+1)*4*(r : ℝ)+(n : ℝ))*(n : ℝ)^l*(n : ℝ)^(j+1) +
          (((l : ℝ)+1)*2*(n : ℝ)^l)*((n : ℝ)*((n : ℝ)-(r : ℝ))^(j+1))) := by
      gcongr
    _ = _ := by
      have ratio : 1-(r : ℝ)/(n : ℝ) = ((n : ℝ)-(r : ℝ))/(n : ℝ) := by
        field_simp
      rw [ratio, div_pow]
      simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

/-- Uniform vertex-block approximation follows from the landmark error bound,
the bounded-VC packing theorem on the actual links, and finite averaging. -/
theorem bounded_approximation : BoundedApproximation := by
  classical
  intro ε hε
  obtain ⟨k,l,m,N,hk,_hm,δ,hδ,params⟩ := W390Packing.landmark_parameters ε hε
  refine ⟨Fintype.card (AnchorLabel k l m), δ, hδ, N, ?_⟩
  intro n hN G hG hfree hfew
  obtain ⟨hn,r,d,hr,_hd,hscalar,hblock,hcov⟩ := params n hN
  obtain ⟨P,hP,hgood⟩ := hcov G hG hfree hfew
  have rare : 2*(k+l)*P.card ≤ n := by
    have hden : 0 < 8*((k : ℝ)+(l : ℝ)+1) := by positivity
    have hquot : (P.card : ℝ) ≤ (n : ℝ)/(8*((k : ℝ)+(l : ℝ)+1)) := by
      exact hP.trans_eq (by rw [one_div, div_eq_mul_inv, mul_comm])
    have hp := (le_div_iff₀ hden).mp hquot
    have hmul : 2*((k : ℝ)+(l : ℝ))*(P.card : ℝ) ≤ (n : ℝ) := by
      apply le_trans _ hp
      nlinarith only [show 0 ≤ (P.card : ℝ) by positivity,
        show 0 ≤ (P.card : ℝ)*(k : ℝ) by positivity,
        show 0 ≤ (P.card : ℝ)*(l : ℝ) by positivity]
    exact_mod_cast hmul
  apply finite_approximation (k := k) (l := l) (m := m) (d := d) (L := d) hn G P rare
  · intro p hp
    obtain ⟨C, hcm, hcd⟩ := hgood p hp
    exact ⟨C,hcm.le,hcd.le⟩
  · exact hε
  · let e := W390Quartets.color G
    let S := ∑ s : Fin k → Fin n, ∑ t : Fin l → Fin n, tripleError e (sampledRule e false s t)
    have draw := expected_graphPredict_error e (color_swap G) false r k l
    simp only [Fintype.card_fin] at draw
    have hdanger : (badOrdered e : ℝ) ≤ 256*δ*(n : ℝ)^4 := by
      have natBound : badOrdered e ≤ 256*(W390.singleFour G).card := W390Quartets.sum_bad_pivots_le G hG hfree
      have hb : (badOrdered e : ℝ) ≤ 256*((W390.singleFour G).card : ℝ) := by exact_mod_cast natBound
      have hc : (n.choose 4 : ℝ) ≤ (n : ℝ)^4 := by exact_mod_cast Nat.choose_le_pow n 4
      calc
        _ ≤ _ := hb
        _ ≤ 256 * (δ*(n.choose 4 : ℝ)) := by linarith only [hfew]
        _ ≤ 256 * (δ*(n : ℝ)^4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hδ.le) (by norm_num)
        _ = _ := by ring
    have hscaled := error_scaled (S := S) hn hr hk δ hdanger draw
    calc
      (S : ℝ) ≤ _ := hscaled
      _ ≤ (n : ℝ)^(k+l)*(n : ℝ)^3*(ε/4) :=
        mul_le_mul_of_nonneg_left hscalar.le (by positivity)
      _ = _ := by ring
  · push_cast
    have hscaled := mul_le_mul_of_nonneg_left hblock (sq_nonneg (n : ℝ))
    nlinarith only [hscaled]

end W390Approximation
