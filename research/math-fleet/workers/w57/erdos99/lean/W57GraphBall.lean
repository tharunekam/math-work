import FormalConjectures.ErdosProblems.«99»
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Set Metric EuclideanGeometry

namespace W57.GraphBall

/-- A ball containing a connected partial configuration can absorb a new
vertex joined by a unit-length edge at a cost of half a unit of radius. -/
private theorem extend_ball (c z : ℝ²) {r : ℝ} (hr : 0 ≤ r)
    (hz : dist z c ≤ r + 1) :
    ∃ c' : ℝ², (∀ w : ℝ², dist w c ≤ r → dist w c' ≤ r + 1 / 2) ∧
      dist z c' ≤ r + 1 / 2 := by
  let t : ℝ := 1 / (2 * (r + 1))
  have hr' : 0 < r + 1 := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have htR : t * (r + 1) = 1 / 2 := by
    dsimp [t]
    field_simp
  let c' := c + t • (z - c)
  have hcc : dist c' c ≤ 1 / 2 := calc
    dist c' c = t * dist z c := by simp [c', dist_eq_norm, norm_smul, abs_of_nonneg ht]
    _ ≤ t * (r + 1) := mul_le_mul_of_nonneg_left hz ht
    _ = 1 / 2 := htR
  refine ⟨c', ?_, ?_⟩
  · intro w hw
    calc
      dist w c' ≤ dist w c + dist c c' := dist_triangle _ _ _
      _ ≤ r + 1 / 2 := add_le_add hw (by simpa only [dist_comm c c'] using hcc)
  · have hvec : z - c' = (1 - t) • (z - c) := by
      dsimp [c']
      rw [sub_smul, one_smul]
      abel
    calc
      dist z c' = (1 - t) * dist z c := by
        rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1),
          dist_eq_norm]
      _ ≤ (1 - t) * (r + 1) := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht1)
      _ = r + 1 / 2 := by linarith [sub_mul 1 t (r + 1)]

/-- A finite connected unit-edge graph embedded in the plane is enclosed
in a closed ball of radius (number of vertices − 1)/2. A straight path
with unit steps attains equality. -/
theorem connected_enclosing_ball {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (f : V → ℝ²)
    (hedge : ∀ ⦃v w : V⦄, G.Adj v w → dist (f v) (f w) ≤ 1) :
    ∃ c : ℝ², ∀ v, dist (f v) c ≤ ((Fintype.card V : ℝ) - 1) / 2 := by
  classical
  let good (s : Finset V) := ∃ c : ℝ², ∀ v ∈ s, dist (f v) c ≤ ((s.card : ℝ) - 1) / 2
  have grow (s : Finset V) (hne : s.Nonempty) (hs : s ≠ Finset.univ) :
      ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
    by_contra! hclosed
    have hstep : ∀ ⦃x y⦄, x ∈ s → G.Adj x y → y ∈ s := by
      intro x y hx hxy
      by_contra hy
      exact hclosed x hx y hy hxy
    obtain ⟨a, ha⟩ := hne
    have hall (y : V) : y ∈ s := by
      have h := (SimpleGraph.reachable_iff_reflTransGen (G := G) a y).mp (hG.preconnected a y)
      induction h with
      | refl => exact ha
      | tail _ e ih => exact hstep ih e
    exact hs (Finset.eq_univ_of_forall hall)
  have extend (s : Finset V) (hne : s.Nonempty) (hc : good s) : good Finset.univ := by
    induction hd : Fintype.card V - s.card using Nat.strong_induction_on generalizing s with
    | h n ih =>
      by_cases hs : s = Finset.univ
      · rwa [hs] at hc
      obtain ⟨x,hx,y,hy,hxy⟩ := grow s hne hs
      obtain ⟨c, hball⟩ := hc
      have hpos : (1 : ℝ) ≤ s.card := by
        exact_mod_cast (show 1 ≤ s.card from hne.card_pos)
      have hyc : dist (f y) c ≤ ((s.card : ℝ) - 1) / 2 + 1 := by
        calc
          dist (f y) c ≤ dist (f y) (f x) + dist (f x) c := dist_triangle _ _ _
          _ ≤ 1 + ((s.card : ℝ) - 1) / 2 := add_le_add (hedge hxy.symm) (hball x hx)
          _ = _ := by ring
      obtain ⟨c', h_old, h_new⟩ := extend_ball c (f y) (by linarith) hyc
      have hcard : (insert y s).card = s.card + 1 := Finset.card_insert_of_notMem hy
      have hlt : s.card < Fintype.card V := by
        simpa only [Finset.card_univ] using
          (Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ s) hs))
      apply ih (Fintype.card V - (insert y s).card) (by omega)
        (insert y s) (Finset.insert_nonempty _ _) _ rfl
      refine ⟨c', ?_⟩
      intro v hv
      rw [hcard, Nat.cast_add, Nat.cast_one]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · linarith
      · linarith [h_old (f v) (hball v hv)]
  obtain ⟨a⟩ := hG.nonempty
  obtain ⟨c, hc⟩ := extend {a} (Finset.singleton_nonempty _) (by
    refine ⟨f a, ?_⟩
    simp)
  exact ⟨c, fun v => by simpa using hc v (Finset.mem_univ v)⟩

end W57.GraphBall

#print axioms W57.GraphBall.connected_enclosing_ball
