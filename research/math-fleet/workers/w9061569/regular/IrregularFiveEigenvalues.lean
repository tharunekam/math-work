import Mathlib

namespace Erdos552

/-- A two-column integral lattice with anchor minor determinant -1. -/
theorem five_eigen_anchor_coefficients (K fl fh r s : ℤ)
    (hl : fl = K*r+(K+1)*s) (hh : fh = (K+1)*r+(K+2)*s) :
    r+s=fh-fl ∧ s=fl-K*(fh-fl) := by
  constructor
  · linear_combination hl-hh
  · linear_combination K*hh-(K+1)*hl

/-- Rank-two isotropic anchor difference: the secondary component has
small squared norm when the principal component has a small difference. -/
theorem five_eigen_isotropic_energy (l m p q : ℝ)
    (h : l*p^2 + m*q^2 = 0) :
    (m*q)^2 = -m*l*p^2 := by
  linear_combination m*h

/-- Integer rounding bounds the entire exceptional mass, not just its support. -/
theorem five_eigen_rounding_mass (y : ℤ) (c : ℝ)
    (hc : |c-1| ≤ 1/2) :
    |(y : ℝ)-1| ≤ 4*((y : ℝ)-c)^2 := by
  by_cases h : y=1
  · subst y
    norm_num <;> positivity
  have hg : 1 ≤ |(y : ℝ)-1| := by
    by_cases h' : y ≤ 0
    · have hr : (y : ℝ) ≤ 0 := by exact_mod_cast h'
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h'' : 2 ≤ y := by omega
      have hr : (2 : ℝ) ≤ y := by exact_mod_cast h''
      rw [abs_of_nonneg (by linarith)]
      linarith
  have he : (y : ℝ) - c + (c - 1) = (y : ℝ) - 1 := by ring
  have ht : |(y : ℝ) - 1| ≤ |(y : ℝ) - c| + |c - 1| := by
    rw [← he]
    exact abs_add_le ((y : ℝ) - c) (c - 1)
  have hr : 1 / 2 ≤ |(y : ℝ) - c| := by linarith
  have hs : 0 ≤ |(y : ℝ) - c| * (2 * |(y : ℝ) - c| - 1) :=
    mul_nonneg (abs_nonneg _) (by linarith)
  nlinarith [sq_abs ((y : ℝ) - c)]

/-- Each marked vertex other than w contributes at most one common
neighbor of w. Directly marked neighbors contribute at most one more
per mark. This is the actual finite graph exception-neighborhood bound. -/
theorem five_eigen_bad_neighbor_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E B : Finset V) (w : V)
    (hw : w ∉ E)
    (hunique : ∀ i j : V, i ≠ j → ∀ u v : V,
      G.Adj i u → G.Adj j u → G.Adj i v → G.Adj j v → u=v)
    (hcovered : ∀ u ∈ B, G.Adj w u ∧
      (u ∈ E ∨ ∃ z ∈ E, G.Adj z u)) :
    B.card ≤ 2*E.card := by
  classical
  let S := B.filter (fun u => u ∈ E)
  let T := B.filter (fun u => u ∉ E)
  have hS : S.card ≤ E.card := Finset.card_le_card (by
    intro u hu
    exact (Finset.mem_filter.mp hu).2)
  have hT : T.card ≤ E.card := by
    have hex (u : ↥T) : ∃ z : V, z ∈ E ∧ G.Adj z u := by
      have hu : (u : V) ∈ B ∧ (u : V) ∉ E := Finset.mem_filter.mp u.property
      rcases (hcovered u hu.1).2 with h | h
      · exact (hu.2 h).elim
      · exact h
    choose z hz using hex
    let f (u : ↥T) : ↥E := ⟨z u, (hz u).1⟩
    have hinj : Function.Injective f := by
      intro u v h
      have he : z u = z v := congrArg (fun t : ↥E => t.val) h
      have hwz : w ≠ z u := by
        intro h'
        exact hw (by simpa only [h'] using (hz u).1)
      apply Subtype.ext
      exact hunique w (z u) hwz u v
        (hcovered u (Finset.mem_filter.mp u.property).1).1 (hz u).2
        (hcovered v (Finset.mem_filter.mp v.property).1).1
        (by simpa only [he] using (hz v).2)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  have hU : S ∪ T = B := by
    ext u
    simp [S, T] <;> tauto
  have hcard := Finset.card_union_le S T
  rw [hU] at hcard
  omega

/-- A leave neighbor whose clean original neighbors must all stay inside
a small leave row is necessarily itself exceptional. -/
theorem five_eigen_leave_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E L : Finset V) (v w : V)
    (hunique : ∀ i j : V, i ≠ j → ∀ u z : V,
      G.Adj i u → G.Adj j u → G.Adj i z → G.Adj j z → u=z)
    (hsmall : L.card + 2*E.card + 1 < G.degree w)
    (htransport : ∀ u, G.Adj w u → u ≠ v → u ∉ E →
      (¬ ∃ z ∈ E, G.Adj z u) → u ∈ L) :
    w ∈ E := by
  classical
  by_contra hw
  let B := (G.neighborFinset w).filter
    (fun u => u ∈ E ∨ ∃ z ∈ E, G.Adj z u)
  have hB : B.card ≤ 2*E.card := five_eigen_bad_neighbor_bound G E B w hw hunique (by
    intro u hu
    have h := Finset.mem_filter.mp hu
    exact ⟨(G.mem_neighborFinset w u).1 h.1, h.2⟩)
  have hsub : G.neighborFinset w ⊆ (L ∪ B) ∪ {v} := by
    intro u hu
    by_cases huv : u=v
    · simp [huv]
    by_cases hb : u ∈ E ∨ ∃ z ∈ E, G.Adj z u
    · have hm : u ∈ B := Finset.mem_filter.mpr ⟨hu, hb⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
    · have hm := htransport u ((G.mem_neighborFinset w u).1 hu) huv
          (fun he => hb (Or.inl he)) (fun he => hb (Or.inr he))
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
  have hcard := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
  have h1 := Finset.card_union_le L B
  have h2 := Finset.card_union_le (L ∪ B) ({v} : Finset V)
  simp only [Finset.card_singleton] at h2
  omega

/-- Once one clean high vertex is triangle saturated, its diagonal and
one clean triangle edge force the cubic to factor as (X+a)(X²-d). -/
theorem five_eigen_clean_factor (d a b c K : ℤ)
    (hK : K=d+a-1)
    (hdiag : d+1+a*(d+1)+c=K+2)
    (hedge : 2*d-1+a+b=K) :
    b = -d ∧ c = -a*d := by
  constructor
  · linarith
  · nlinarith

/-- A nonzero exceptional row correction forbids a triangle edge into
the clean set. If a low clean vertex has an unmatched edge with zero
correction, the cubic quadratic coefficient vanishes. -/
theorem five_eigen_edge_correction (a e : ℤ) (eps : ℤ)
    (h : e=a*(eps-1)) :
    (e ≠ 0 → eps ≠ 1) ∧ (eps=0 → e=0 → a=0) := by
  constructor
  · intro he heps
    subst eps
    simp at h
    exact he h
  · intro heps he
    subst eps
    rw [he] at h
    linarith

/-- The trace of the invariant two-dimensional column space follows
from commutation with the reconstructed rank-two matrix. -/
theorem five_eigen_quotient_trace (d a K p q s : ℤ)
    (hp : p=d) (hq : q=1) (hK : K=d+a-1)
    (hcomm : p=q*K+s) :
    p+s=d+1-a := by
  subst q
  simp only [one_mul] at hcomm
  omega

/-- The final two principal conjugates have trace d+1; the other
eigenvalues belong to 0 and the two square roots of d. Their integer
multiplicity difference cannot cancel this trace for d>1. -/
theorem five_eigen_trace_impossible (d m : ℤ) (hd : 1<d)
    (h : d*m^2=(d+1)^2) : False := by
  have hprod : d*(m^2-d-2)=1 := by nlinarith [h]
  by_cases hk : m^2 - d - 2 ≤ 0
  · have hnon := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ d by omega) hk
    omega
  · have hpos : 1 ≤ m^2 - d - 2 := by omega
    have hle := mul_le_mul_of_nonneg_left hpos (show (0 : ℤ) ≤ d by omega)
    simp only [mul_one] at hle
    omega

end Erdos552

#print axioms Erdos552.five_eigen_anchor_coefficients
#print axioms Erdos552.five_eigen_isotropic_energy
#print axioms Erdos552.five_eigen_rounding_mass
#print axioms Erdos552.five_eigen_bad_neighbor_bound
#print axioms Erdos552.five_eigen_leave_support
#print axioms Erdos552.five_eigen_clean_factor
#print axioms Erdos552.five_eigen_edge_correction
#print axioms Erdos552.five_eigen_quotient_trace
#print axioms Erdos552.five_eigen_trace_impossible
