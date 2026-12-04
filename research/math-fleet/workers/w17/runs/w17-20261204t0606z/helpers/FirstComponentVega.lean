import Mathlib

namespace MathFleetFractionalRounding

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def Q {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * f y else 0

lemma quad_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then f y else 0) ≤
      (∑ y : V, if G.Adj v y then f y else 0)) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x = u then f u + t else if x = v then f v - t else f x) *
        (if y = u then f u + t else if y = v then f v - t else f y) else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0 := by
  let δ : V → ℝ := fun x => if x = u then t else if x = v then -t else 0
  have hf' : ∀ x, (if x = u then f u + t else if x = v then f v - t else f x) =
      f x + δ x := by
    intro x
    by_cases h1 : x = u
    · subst h1
      simp only [δ, ite_true]
    · by_cases h2 : x = v
      · subst h2
        simp only [δ, if_neg h1, ite_true]
        ring
      · simp only [δ, if_neg h1, if_neg h2, add_zero]
  simp_rw [hf']
  have hexp : ∀ x y : V,
      (if G.Adj x y then (f x + δ x) * (f y + δ y) else 0) =
      (if G.Adj x y then f x * f y else 0) +
      (if G.Adj x y then δ x * f y else 0) +
      (if G.Adj x y then f x * δ y else 0) +
      (if G.Adj x y then δ x * δ y else 0) := by
    intro x y
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hterm1 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * f y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) -
        (∑ y : V, if G.Adj v y then f y else 0)) := by
    have h1 : ∀ x : V, (∑ y : V, if G.Adj x y then δ x * f y else 0) =
        δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    simp_rw [h1]
    have hsplit : ∑ x : V, δ x * (∑ y : V, if G.Adj x y then f y else 0) =
        ∑ x ∈ ({u, v} : Finset V), δ x *
          (∑ y : V, if G.Adj x y then f y else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [δ, if_neg hx.1, if_neg hx.2, zero_mul]
    rw [hsplit, Finset.sum_pair huv]
    simp only [δ, ite_true, if_neg huv.symm]
    ring
  have hterm2 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * δ y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) -
        (∑ y : V, if G.Adj v y then f y else 0)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ y x : V, (if G.Adj x y then f x * δ y else 0) =
        (if G.Adj y x then δ y * f x else 0) := by
      intro y x
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h.symm, mul_comm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [hcomm]
    exact hterm1
  have hterm3 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * δ y else 0) ≤ 0 := by
    have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then δ x * δ y else 0) =
        ∑ x ∈ ({u, v} : Finset V), ∑ y ∈ ({u, v} : Finset V),
          (if G.Adj x y then δ x * δ y else 0) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ u ∧ x ≠ v := by
          simpa [Finset.mem_sdiff, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [δ, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [δ, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
    rw [hsplit, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
    simp only [G.loopless.irrefl, ite_false, zero_add, add_zero, δ, ite_true, if_neg huv.symm]
    by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h.symm]
      nlinarith
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      linarith
  nlinarith

theorem bounded_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w f : V → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ w x) :
    ∃ g : V → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ w x) ∧
      (∑ x, g x) = (∑ x, f x) ∧ Q G g ≤ Q G f ∧
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1 := by
  classical
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ w x) →
      ∃ k : V → ℝ, (∀ x, 0 ≤ k x ∧ k x ≤ w x) ∧
        (∑ x, k x) = (∑ x, g x) ∧ Q G k ≤ Q G g ∧
        (Finset.univ.filter (fun x : V => 0 < k x ∧ k x < w x)).card ≤ 1 by
    exact h _ f (le_refl _) hf
  intro m
  induction m with
  | zero =>
    intro g hcard hg
    exact ⟨g, hg, rfl, le_refl _, by omega⟩
  | succ m ih =>
    intro g hcard hg
    let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
    by_cases hsmall : F.card ≤ 1
    · exact ⟨g, hg, rfl, le_refl _, hsmall⟩
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then g y else 0) ≤
              (∑ y : V, if G.Adj v y then g y else 0) := by
        rcases le_total
          (∑ y : V, if G.Adj a y then g y else 0)
          (∑ y : V, if G.Adj b y then g y else 0) with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (w u - g u) (g v)
      have ht_pos : 0 < t := lt_min (sub_pos.mpr hu.2) hv.1
      have ht : 0 ≤ t := le_of_lt ht_pos
      let g' : V → ℝ := fun x =>
        if x = u then g u + t else if x = v then g v - t else g x
      have hg' : ∀ x, 0 ≤ g' x ∧ g' x ≤ w x := by
        intro x
        by_cases h1 : x = u
        · subst x
          simp only [g', ite_true]
          have hle : t ≤ w u - g u := min_le_left _ _
          constructor <;> linarith [(hg u).1, (hg u).2]
        · by_cases h2 : x = v
          · subst x
            simp only [g', if_neg h1, ite_true]
            have hle : t ≤ g v := min_le_right _ _
            constructor <;> linarith [(hg v).1, (hg v).2]
          · simp only [g', if_neg h1, if_neg h2]
            exact hg x
      have hsum : (∑ x : V, g' x) = (∑ x : V, g x) := by
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) =
              ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hquad : Q G g' ≤ Q G g := by
        simpa only [Q, g'] using quad_shift_le G g u v huv t ht hdeg
      have hFsub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < w x) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst x
            exact huF
          · by_cases h2 : x = v
            · subst x
              exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (w u - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have hmem : u ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact huF
            have hlt := (Finset.mem_filter.mp hmem).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt
            linarith
          · have hmem : v ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact hvF
            have hgt := (Finset.mem_filter.mp hmem).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt
            linarith
      have hcard_lt : (Finset.univ.filter
          (fun x : V => 0 < g' x ∧ g' x < w x)).card < F.card :=
        Finset.card_lt_card hFsub
      dsimp only [F] at hcard_lt
      obtain ⟨k, hk, hksum, hkquad, hkcard⟩ := ih g' (by omega) hg'
      exact ⟨k, hk, hksum.trans hsum, le_trans hkquad hquad, hkcard⟩

theorem one_partial_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (w g : V → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ w x)
    (hsum : (∑ x, g x) = 1 / 2)
    (hcard : (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) = g := by
  classical
  let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
  obtain ⟨j, hjcover⟩ : ∃ j : V, ∀ z ∈ F, z = j := by
    by_cases hF : F.Nonempty
    · obtain ⟨j, hj⟩ := hF
      refine ⟨j, ?_⟩
      intro z hz
      by_contra hne
      have hbig : 1 < F.card := Finset.one_lt_card.mpr ⟨z, hz, j, hj, hne⟩
      dsimp only [F] at hbig
      omega
    · refine ⟨Classical.arbitrary V, ?_⟩
      intro z hz
      exact (hF ⟨z, hz⟩).elim
  let I := Finset.univ.filter (fun z : V => g z = w z ∧ z ≠ j)
  have hj : j ∉ I := by simp [I]
  have hIg : ∀ z ∈ I, g z = w z := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2.1
  have hzero : ∀ z : V, z ∉ I → z ≠ j → g z = 0 := by
    intro z hz hzj
    have hne : g z ≠ w z := by
      intro he
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hzj⟩)
    by_cases hpos : 0 < g z
    · have hlt : g z < w z := by
        rcases lt_or_eq_of_le (hg z).2 with hlt | he
        · exact hlt
        · exact (hne he).elim
      exact (hzj (hjcover z (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hpos, hlt⟩))).elim
    · exact le_antisymm (le_of_not_gt hpos) (hg z).1
  have hsupport : (∑ z ∈ insert j I, g z) = (∑ z : V, g z) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro z hzuniv hz
    have hz' : z ≠ j ∧ z ∉ I := by
      simpa only [Finset.mem_insert, not_or] using hz
    exact hzero z hz'.2 hz'.1
  have hsplit : (∑ z : V, g z) = g j + (∑ z ∈ I, w z) := by
    rw [← hsupport, Finset.sum_insert hj]
    congr 1
    exact Finset.sum_congr rfl hIg
  have hres : 1 / 2 - (∑ z ∈ I, w z) = g j := by
    linarith only [hsum, hsplit]
  have hmass : (∑ z ∈ I, w z) ≤ 1 / 2 := by
    linarith only [hsum, hsplit, (hg j).1]
  refine ⟨I, j, hj, hmass, ?_, ?_⟩
  · rw [hres]
    exact (hg j).2
  · funext z
    by_cases hz : z ∈ I
    · simp only [if_pos hz]
      exact (hIg z hz).symm
    · by_cases hzj : z = j
      · subst z
        simp only [if_neg hj, ite_true, hres]
      · simp only [if_neg hz, if_neg hzj]
        exact (hzero z hz hzj).symm

theorem half_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x)
    (hmass : (∑ x, s x) = 1 / 2) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      Q G (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) ≤ Q G s := by
  classical
  obtain ⟨g, hg, hgsum, hgquad, hgcard⟩ := bounded_round G w s hs
  obtain ⟨I, j, hj, hI, hp, heq⟩ :=
    one_partial_to_mask w g hg (hgsum.trans hmass) hgcard
  refine ⟨I, j, hj, hI, hp, ?_⟩
  simpa only [heq] using hgquad

end MathFleetFractionalRounding

namespace MathFleetNatProfiles
open scoped BigOperators

/-- A fixed rational allocation certified by integer mass and edge totals
gives an ordinary sparse half whenever the vertex capacities contain it. -/
theorem sparse_mask_of_nat_profile
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (c : V → ℕ)
    (hsum : (∑ v : V, c v) = 500)
    (hcost : (∑ u : V, ∑ v : V,
      if G.Adj u v then c u*c v else 0) ≤ 40000)
    (hcap : ∀ v, (c v : ℝ) ≤ 1000*w v) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q G
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  classical
  let f : V → ℝ := fun v => (c v : ℝ)/1000
  have hf (v : V) : 0 ≤ f v ∧ f v ≤ w v := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · change (c v : ℝ)/1000 ≤ w v
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<1000)).mpr
      simpa only [mul_comm] using hcap v
  have hsumR : (∑ v : V, (c v : ℝ)) = 500 := by
    exact_mod_cast hsum
  have hmass : (∑ v : V, f v) = (1:ℝ)/2 := by
    dsimp only [f]
    rw [← Finset.sum_div,hsumR]
    norm_num
  have hcostR : (∑ u : V, ∑ v : V,
      if G.Adj u v then (c u : ℝ)*(c v : ℝ) else 0) ≤ 40000 := by
    exact_mod_cast hcost
  have henergy : MathFleetFractionalRounding.Q G f =
      (∑ u : V, ∑ v : V,
        if G.Adj u v then (c u : ℝ)*(c v : ℝ) else 0)/1000000 := by
    simp only [MathFleetFractionalRounding.Q,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : G.Adj u v
    · simp only [h,if_true,f]
      ring
    · simp [h]
  have hbound : MathFleetFractionalRounding.Q G f ≤ (1:ℝ)/25 := by
    rw [henergy]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<1000000)).mpr
    norm_num
    exact hcostR
  obtain ⟨I,j,hj,hI,hp,hQ⟩ :=
    MathFleetFractionalRounding.half_to_mask G w f hf hmass
  refine ⟨I,j,hj,hI,hp,?_⟩
  linarith only [hQ,hbound]

end MathFleetNatProfiles


namespace MathFleetCapacityProfiles
noncomputable section
open scoped BigOperators

def orderedEnergy {W : Type*} [Fintype W]
    (R : W → W → Prop) [DecidableRel R] (w : W → ℝ) : ℝ :=
  ∑ u : W, ∑ v : W, if R u v then w u*w v else 0

variable {V K : Type*} [Fintype V] [Fintype K]
variable [DecidableEq V] [DecidableEq K]

def groupMass (g : V → K) (w : V → ℝ) (i : K) : ℝ :=
  ∑ v : V, if g v = i then w v else 0

def groupPair (g : V → K) (f : V → V → ℝ) (i j : K) : ℝ :=
  ∑ u : V, if g u = i then
    (∑ v : V, if g v = j then f u v else 0) else 0

theorem sum_fibers (g : V → K) (f : V → ℝ) (H : K → ℝ) :
    (∑ i : K, H i*(∑ v : V, if g v = i then f v else 0)) =
      ∑ v : V, H (g v)*f v := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [mul_ite, mul_zero]
  simp

theorem sum_pair_fibers
    (g : V → K) (f : V → V → ℝ) (H : K → K → ℝ) :
    (∑ i : K, ∑ j : K, H i j*groupPair g f i j) =
      ∑ u : V, ∑ v : V, H (g u) (g v)*f u v := by
  unfold groupPair
  rw [Finset.sum_comm]
  calc
    (∑ j : K, ∑ i : K, H i j*
      (∑ u : V, if g u = i then
        (∑ v : V, if g v = j then f u v else 0) else 0)) =
        ∑ j : K, ∑ u : V, H (g u) j*
          (∑ v : V, if g v = j then f u v else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact sum_fibers g
        (fun u => ∑ v : V, if g v = j then f u v else 0)
        (fun i => H i j)
    _ = ∑ u : V, ∑ j : K, H (g u) j*
          (∑ v : V, if g v = j then f u v else 0) := Finset.sum_comm
    _ = ∑ u : V, ∑ v : V, H (g u) (g v)*f u v := by
      apply Finset.sum_congr rfl
      intro u hu
      exact sum_fibers g (f u) (H (g u))

theorem groupMass_nonneg
    (g : V → K) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (i : K) :
    0 ≤ groupMass g w i := by
  unfold groupMass
  apply Finset.sum_nonneg
  intro v hv
  split_ifs <;> simp_all

theorem groupMass_sum (g : V → K) (w : V → ℝ) :
    (∑ i : K, groupMass g w i) = ∑ v : V, w v := by
  simpa only [groupMass, one_mul] using
    sum_fibers g w (fun _ => (1 : ℝ))

theorem groupPair_product (g : V → K) (w : V → ℝ) (i j : K) :
    groupPair g (fun u v => w u*w v) i j =
      groupMass g w i*groupMass g w j := by
  unfold groupPair groupMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hi : g u = i
  · simp only [hi, if_true]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
  · simp [hi]

theorem groupMass_scale
    (g : V → K) (w : V → ℝ) (t : K → ℝ) (i : K) :
    groupMass g (fun v => w v*t (g v)) i = t i*groupMass g w i := by
  unfold groupMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hi : g v = i
  · simp only [hi, if_true]
    ring
  · simp [hi]

theorem quotient_energy_identity
    (E : K → K → Prop) [DecidableRel E] (g : V → K) (s : V → ℝ) :
    orderedEnergy (fun u v => E (g u) (g v)) s =
      orderedEnergy E (groupMass g s) := by
  have h := sum_pair_fibers g (fun u v => s u*s v)
    (fun i j => if E i j then (1 : ℝ) else 0)
  simp only [groupPair_product, ite_mul, one_mul, zero_mul] at h
  exact h.symm

theorem quotient_energy_bound
    (R : V → V → Prop) [DecidableRel R]
    (E : K → K → Prop) [DecidableRel E]
    (g : V → K) (s : V → ℝ) (hs : ∀ v, 0 ≤ s v)
    (hcover : ∀ u v, R u v → E (g u) (g v)) :
    orderedEnergy R s ≤ orderedEnergy E (groupMass g s) := by
  calc
    orderedEnergy R s ≤ orderedEnergy (fun u v => E (g u) (g v)) s := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      by_cases hr : R u v
      · simpa only [if_pos hr, if_pos (hcover u v hr)] using
          (le_rfl : s u*s v ≤ s u*s v)
      · simp only [hr, if_false]
        by_cases he : E (g u) (g v)
        · simp only [he, if_true]
          exact mul_nonneg (hs u) (hs v)
        · simp [he]
    _ = orderedEnergy E (groupMass g s) := quotient_energy_identity E g s

/-- Every nonnegative class allocation within the available class masses
lifts to a bounded vertex allocation, preserving every class mass exactly.
The quotient relation only needs to contain actual interclass edges.
Zero-mass classes and an unused dummy class are allowed. -/
theorem exists_fractional_profile
    (R : V → V → Prop) [DecidableRel R]
    (E : K → K → Prop) [DecidableRel E]
    (g : V → K) (w : V → ℝ) (a : K → ℝ)
    (hw : ∀ v, 0 ≤ w v) (ha : ∀ i, 0 ≤ a i)
    (hcap : ∀ i, a i ≤ groupMass g w i)
    (hcover : ∀ u v, R u v → E (g u) (g v)) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∀ i, groupMass g s i = a i) ∧
      (∑ v : V, s v) = (∑ i : K, a i) ∧
      orderedEnergy R s ≤ orderedEnergy E a := by
  let t : K → ℝ := fun i => a i/groupMass g w i
  have ht0 (i : K) : 0 ≤ t i :=
    div_nonneg (ha i) (groupMass_nonneg g w hw i)
  have htmass (i : K) : t i*groupMass g w i = a i := by
    by_cases hz : groupMass g w i = 0
    · have ha0 : a i = 0 := le_antisymm (by simpa [hz] using hcap i) (ha i)
      simp [t, hz, ha0]
    · exact div_mul_cancel₀ _ hz
  have ht1 (i : K) : t i ≤ 1 := by
    by_cases hz : groupMass g w i = 0
    · simp [t, hz]
    · have hm : 0 < groupMass g w i :=
        lt_of_le_of_ne (groupMass_nonneg g w hw i) (Ne.symm hz)
      exact (div_le_one hm).mpr (hcap i)
  let s : V → ℝ := fun v => w v*t (g v)
  have hs0 (v : V) : 0 ≤ s v := mul_nonneg (hw v) (ht0 (g v))
  have hs1 (v : V) : s v ≤ w v := by
    change w v*t (g v) ≤ w v
    calc
      w v*t (g v) ≤ w v*1 := mul_le_mul_of_nonneg_left (ht1 (g v)) (hw v)
      _ = w v := mul_one _
  have hmasses (i : K) : groupMass g s i = a i :=
    (groupMass_scale g w t i).trans (htmass i)
  have hsum : (∑ v : V, s v) = ∑ i : K, a i := by
    rw [← groupMass_sum g s]
    exact Finset.sum_congr rfl (fun i hi => hmasses i)
  have he := quotient_energy_bound R E g s hs0 hcover
  have hmassfn : groupMass g s = a := funext hmasses
  rw [hmassfn] at he
  exact ⟨s, fun v => ⟨hs0 v, hs1 v⟩, hmasses, hsum, he⟩

/-- Exact class capacity and quotient-energy certificates produce a
fractional half-set suitable for the existing half_to_mask rounding lemma. -/
theorem exists_half_of_group_capacities
    (R : V → V → Prop) [DecidableRel R]
    (E : K → K → Prop) [DecidableRel E]
    (g : V → K) (w : V → ℝ) (a : K → ℝ)
    (hw : ∀ v, 0 ≤ w v) (ha : ∀ i, 0 ≤ a i)
    (hcap : ∀ i, a i ≤ groupMass g w i)
    (hcover : ∀ u v, R u v → E (g u) (g v))
    (htotal : (∑ i : K, a i) = 1/2)
    (hcost : orderedEnergy E a ≤ 1/25) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v : V, s v) = 1/2 ∧ orderedEnergy R s ≤ 1/25 := by
  obtain ⟨s, hs, _, hsum, henergy⟩ :=
    exists_fractional_profile R E g w a hw ha hcap hcover
  exact ⟨s, hs, hsum.trans htotal, henergy.trans hcost⟩

end
end MathFleetCapacityProfiles


namespace MathFleetNatProfiles
open scoped BigOperators

theorem sparse_mask_of_nat_group_profile
    {V K : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : K → K → Prop) [DecidableRel R]
    (label : V → K) (w : V → ℝ) (c : K → ℕ)
    (hw : ∀ v, 0 ≤ w v)
    (hcover : ∀ u v, G.Adj u v → R (label u) (label v))
    (hsum : (∑ k : K, c k) = 500)
    (hcost : (∑ k : K, ∑ l : K, if R k l then c k*c l else 0) ≤ 40000)
    (hcap : ∀ k, (c k : ℝ) ≤ 1000*MathFleetCapacityProfiles.groupMass label w k) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q G
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  let a : K → ℝ := fun k => (c k : ℝ)/1000
  have ha (k : K) : 0 ≤ a k :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hacap (k : K) : a k ≤ MathFleetCapacityProfiles.groupMass label w k := by
    change (c k : ℝ)/1000 ≤ _
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<1000)).mpr
    simpa only [mul_comm] using hcap k
  have hsumR : (∑ k : K, (c k : ℝ)) = 500 := by exact_mod_cast hsum
  have hmass : (∑ k : K, a k) = (1:ℝ)/2 := by
    dsimp only [a]
    rw [← Finset.sum_div,hsumR]
    norm_num
  have hcostR : (∑ k : K, ∑ l : K,
      if R k l then (c k : ℝ)*(c l : ℝ) else 0) ≤ 40000 := by
    exact_mod_cast hcost
  have henergy : MathFleetCapacityProfiles.orderedEnergy R a =
      (∑ k : K, ∑ l : K,
        if R k l then (c k : ℝ)*(c l : ℝ) else 0)/1000000 := by
    simp only [MathFleetCapacityProfiles.orderedEnergy,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    by_cases h : R k l
    · simp only [h,if_true,a]
      ring
    · simp [h]
  have hbound : MathFleetCapacityProfiles.orderedEnergy R a ≤ (1:ℝ)/25 := by
    rw [henergy]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<1000000)).mpr
    norm_num
    exact hcostR
  obtain ⟨f,hf,hm,hQ⟩ :=
    MathFleetCapacityProfiles.exists_half_of_group_capacities
      G.Adj R label w a hw ha hacap hcover hmass hbound
  change MathFleetFractionalRounding.Q G f ≤ (1 : ℝ)/25 at hQ
  obtain ⟨I,j,hj,hI,hp,hE⟩ :=
    MathFleetFractionalRounding.half_to_mask G w f hf hm
  exact ⟨I,j,hj,hI,hp,by linarith only [hE,hQ]⟩

end MathFleetNatProfiles

namespace MathFleetVegaStructure

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance


theorem adj_symmetric : ∀ x y : V, adj x y ↔ adj y x := by decide
theorem adj_triangle_free :
    ∀ x y z : V, adj x y → adj y z → ¬ adj x z := by decide
end MathFleetVegaStructure
namespace MathFleetCanonicalVega

open scoped Classical

def graph : SimpleGraph MathFleetVegaStructure.V where
  Adj := MathFleetVegaStructure.adj
  symm := ⟨fun x y h => (MathFleetVegaStructure.adj_symmetric x y).mp h⟩
  loopless := ⟨fun x h => MathFleetVegaStructure.adj_triangle_free x x x h h h⟩

instance : DecidableRel graph.Adj := by
  change DecidableRel MathFleetVegaStructure.adj
  infer_instance

end MathFleetCanonicalVega

namespace MathFleetNatGroupVega

open scoped BigOperators
abbrev K := Fin 8
abbrev V := MathFleetVegaStructure.V

def label : V → K
  | Sum.inl p =>
      if p.val = 0 then 0 else if p.val = 5 then 1
      else if p.val = 6 ∨ p.val = 7 then 2 else 7
  | Sum.inr p =>
      if p.val = 1 then 3 else if p.val = 3 then 4
      else if p.val = 5 then 5 else if p.val = 6 then 6 else 7

def quotientAdj (i j : K) : Prop :=
  i = 7 ∨ j = 7 ∨
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
  (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
  (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
  (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)

instance : DecidableRel quotientAdj := by
  intro i j
  unfold quotientAdj
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem covers : ∀ u v : V,
    MathFleetVegaStructure.adj u v → quotientAdj (label u) (label v) := by
  decide

theorem quotientAdj_symmetric : ∀ i j : K,
    quotientAdj i j ↔ quotientAdj j i := by decide

def members : K → Finset V :=
  ![{Sum.inl 0},
    {Sum.inl 5},
    {Sum.inl 6, Sum.inl 7},
    {Sum.inr 1},
    {Sum.inr 3},
    {Sum.inr 5},
    {Sum.inr 6},
    {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4,
     Sum.inr 0, Sum.inr 2, Sum.inr 4, Sum.inr 7}]

theorem label_fibers : ∀ i : K,
    Finset.univ.filter (fun v : V => label v = i) = members i := by
  decide

theorem groupMass_eq_sum_members (w : V → ℝ) (i : K) :
    MathFleetCapacityProfiles.groupMass label w i =
      ∑ v ∈ members i, w v := by
  classical
  unfold MathFleetCapacityProfiles.groupMass
  rw [← Finset.sum_filter, label_fibers]

theorem label_mass (w : V → ℝ) (k : Fin 7) :
    MathFleetCapacityProfiles.groupMass label w k.castSucc =
      ![w (Sum.inl 0), w (Sum.inl 5),
        w (Sum.inl 6) + w (Sum.inl 7),
        w (Sum.inr 1), w (Sum.inr 3), w (Sum.inr 5), w (Sum.inr 6)] k := by
  fin_cases k <;>
    norm_num [groupMass_eq_sum_members, members, Fin.ext_iff,
      Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem mass0 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 0 = w (Sum.inl 0) := by
  simpa using label_mass w 0

theorem mass1 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 1 = w (Sum.inl 5) := by
  simpa using label_mass w 1

theorem mass2 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 2 =
      w (Sum.inl 6) + w (Sum.inl 7) := by
  simpa using label_mass w 2

theorem mass3 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 3 = w (Sum.inr 1) := by
  simpa using label_mass w 3

theorem mass4 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 4 = w (Sum.inr 3) := by
  simpa using label_mass w 4

theorem mass5 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 5 = w (Sum.inr 5) := by
  simpa using label_mass w 5

theorem mass6 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 6 = w (Sum.inr 6) := by
  simpa using label_mass w 6

end MathFleetNatGroupVega


namespace MathFleetNatGroupVega
open scoped BigOperators

def firstProfile : K → ℕ := ![7,52,117,82,74,124,44,0]

theorem firstProfile_mass : (∑ k : K, firstProfile k) = 500 := by decide

theorem firstProfile_energy :
    (∑ k : K, ∑ l : K,
      if quotientAdj k l then firstProfile k*firstProfile l else 0) = 39308 := by decide

theorem firstProfile_sparse_of_capacities
    (w : MathFleetVegaStructure.V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hcap : ∀ k : K, (firstProfile k : ℝ) ≤
      1000*MathFleetCapacityProfiles.groupMass label w k) :
    ∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V),
      j ∉ I ∧ (∑ v ∈ I, w v) ≤ (1 : ℝ)/2 ∧
      (1 : ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v = j then
          (1 : ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  apply MathFleetNatProfiles.sparse_mask_of_nat_group_profile
    MathFleetCanonicalVega.graph quotientAdj label w firstProfile hw
    covers firstProfile_mass
  · rw [firstProfile_energy]
    decide
  · exact hcap

/-- The two vertices6 and7 share one capacity requirement, so the certificate
does not impose separate coordinate thresholds on that pair. -/
theorem firstProfile_fits
    (w : MathFleetVegaStructure.V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h0 : (7 : ℝ) ≤ 1000*w (Sum.inl 0))
    (h1 : (52 : ℝ) ≤ 1000*w (Sum.inl 5))
    (h2 : (117 : ℝ) ≤ 1000*(w (Sum.inl 6)+w (Sum.inl 7)))
    (h3 : (82 : ℝ) ≤ 1000*w (Sum.inr 1))
    (h4 : (74 : ℝ) ≤ 1000*w (Sum.inr 3))
    (h5 : (124 : ℝ) ≤ 1000*w (Sum.inr 5))
    (h6 : (44 : ℝ) ≤ 1000*w (Sum.inr 6)) :
    ∀ k : K, (firstProfile k : ℝ) ≤
      1000*MathFleetCapacityProfiles.groupMass label w k := by
  intro k
  fin_cases k
  · simpa [firstProfile, mass0] using h0
  · simpa [firstProfile, mass1] using h1
  · simpa [firstProfile, mass2] using h2
  · simpa [firstProfile, mass3] using h3
  · simpa [firstProfile, mass4] using h4
  · simpa [firstProfile, mass5] using h5
  · simpa [firstProfile, mass6] using h6
  · have h := MathFleetCapacityProfiles.groupMass_nonneg label w hw (7 : K)
    simpa [firstProfile] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) h

theorem firstProfile_sparse
    (w : MathFleetVegaStructure.V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h0 : (7 : ℝ) ≤ 1000*w (Sum.inl 0))
    (h1 : (52 : ℝ) ≤ 1000*w (Sum.inl 5))
    (h2 : (117 : ℝ) ≤ 1000*(w (Sum.inl 6)+w (Sum.inl 7)))
    (h3 : (82 : ℝ) ≤ 1000*w (Sum.inr 1))
    (h4 : (74 : ℝ) ≤ 1000*w (Sum.inr 3))
    (h5 : (124 : ℝ) ≤ 1000*w (Sum.inr 5))
    (h6 : (44 : ℝ) ≤ 1000*w (Sum.inr 6)) :
    ∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V),
      j ∉ I ∧ (∑ v ∈ I, w v) ≤ (1 : ℝ)/2 ∧
      (1 : ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v = j then
          (1 : ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  exact firstProfile_sparse_of_capacities w hw
    (firstProfile_fits w hw h0 h1 h2 h3 h4 h5 h6)


end MathFleetNatGroupVega


namespace MathFleetNatGroupVega
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem univ_K : (Finset.univ : Finset K) = {0,1,2,3,4,5,6,7} := by decide

theorem sum_K (f : K → ℝ) :
    (∑ k : K, f k) = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7 := by
  norm_num [univ_K, Fin.ext_iff] <;> ring

/-- Only the split between the two shores of the isolated edge is variable. -/
noncomputable def componentProfile (u v : ℝ) : K → ℝ :=
  ![7/1000,52/1000,u,82/1000,74/1000,v,44/1000,0]

theorem componentProfile0 (u v : ℝ) : componentProfile u v 0 = 7/1000 := rfl
theorem componentProfile1 (u v : ℝ) : componentProfile u v 1 = 52/1000 := rfl
theorem componentProfile2 (u v : ℝ) : componentProfile u v 2 = u := rfl
theorem componentProfile3 (u v : ℝ) : componentProfile u v 3 = 82/1000 := rfl
theorem componentProfile4 (u v : ℝ) : componentProfile u v 4 = 74/1000 := rfl
theorem componentProfile5 (u v : ℝ) : componentProfile u v 5 = v := rfl
theorem componentProfile6 (u v : ℝ) : componentProfile u v 6 = 44/1000 := rfl
theorem componentProfile7 (u v : ℝ) : componentProfile u v 7 = 0 := rfl

theorem componentProfile_mass (u v : ℝ) :
    (∑ k : K, componentProfile u v k) = (259 : ℝ)/1000+u+v := by
  rw [sum_K]
  simp only [componentProfile0, componentProfile1, componentProfile2,
    componentProfile3, componentProfile4, componentProfile5,
    componentProfile6, componentProfile7]
  ring

theorem componentProfile_energy (u v : ℝ) :
    MathFleetCapacityProfiles.orderedEnergy quotientAdj (componentProfile u v) =
      (10292 : ℝ)/1000000+2*u*v := by
  simp only [MathFleetCapacityProfiles.orderedEnergy, sum_K,
    componentProfile0, componentProfile1, componentProfile2,
    componentProfile3, componentProfile4, componentProfile5,
    componentProfile6, componentProfile7]
  norm_num [quotientAdj, Fin.ext_iff] <;> ring

/-- A single total-capacity inequality replaces both shore thresholds.
The edge component's energy is bounded by half the square of its fixed mass. -/
theorem firstComponent_sparse
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (h0 : (7 : ℝ) ≤ 1000*w (Sum.inl 0))
    (h1 : (52 : ℝ) ≤ 1000*w (Sum.inl 5))
    (h2 : (241 : ℝ) ≤
      1000*(w (Sum.inl 6)+w (Sum.inl 7)+w (Sum.inr 5)))
    (h3 : (82 : ℝ) ≤ 1000*w (Sum.inr 1))
    (h4 : (74 : ℝ) ≤ 1000*w (Sum.inr 3))
    (h6 : (44 : ℝ) ≤ 1000*w (Sum.inr 6)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ (1 : ℝ)/2 ∧
      (1 : ℝ)/2-(∑ z ∈ I, w z) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun z => if z ∈ I then w z else if z = j then
          (1 : ℝ)/2-(∑ t ∈ I, w t) else 0) ≤ 1 := by
  let x : ℝ := MathFleetCapacityProfiles.groupMass label w 2
  let y : ℝ := MathFleetCapacityProfiles.groupMass label w 5
  let m : ℝ := 241/1000
  let u : ℝ := min x m
  let v : ℝ := m-u
  have hx0 : 0 ≤ x := MathFleetCapacityProfiles.groupMass_nonneg label w hw 2
  have hy0 : 0 ≤ y := MathFleetCapacityProfiles.groupMass_nonneg label w hw 5
  have hm0 : 0 ≤ m := by norm_num [m]
  have htotal : m ≤ x+y := by
    dsimp only [m, x, y]
    rw [mass2, mass5]
    linarith only [h2]
  have hu0 : 0 ≤ u := le_min hx0 hm0
  have hux : u ≤ x := min_le_left _ _
  have hum : u ≤ m := min_le_right _ _
  have hv0 : 0 ≤ v := sub_nonneg.mpr hum
  have hvy : v ≤ y := by
    change m-min x m ≤ y
    by_cases hxm : x ≤ m
    · rw [min_eq_left hxm]
      linarith only [htotal]
    · have hmx : m ≤ x := le_of_lt (lt_of_not_ge hxm)
      rw [min_eq_right hmx]
      simpa using hy0
  have huv : u+v = (241 : ℝ)/1000 := by
    dsimp only [v, m]
    ring
  let a : K → ℝ := componentProfile u v
  have ha (k : K) : 0 ≤ a k := by
    fin_cases k
    · change (0 : ℝ) ≤ 7/1000
      norm_num
    · change (0 : ℝ) ≤ 52/1000
      norm_num
    · exact hu0
    · change (0 : ℝ) ≤ 82/1000
      norm_num
    · change (0 : ℝ) ≤ 74/1000
      norm_num
    · exact hv0
    · change (0 : ℝ) ≤ 44/1000
      norm_num
    · exact le_rfl
  have hcap (k : K) :
      a k ≤ MathFleetCapacityProfiles.groupMass label w k := by
    fin_cases k
    · change (7 : ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w (0 : K)
      rw [mass0]
      linarith only [h0]
    · change (52 : ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w (1 : K)
      rw [mass1]
      linarith only [h1]
    · exact hux
    · change (82 : ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w (3 : K)
      rw [mass3]
      linarith only [h3]
    · change (74 : ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w (4 : K)
      rw [mass4]
      linarith only [h4]
    · exact hvy
    · change (44 : ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w (6 : K)
      rw [mass6]
      linarith only [h6]
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 7
  have hmass : (∑ k : K, a k) = (1 : ℝ)/2 := by
    rw [show a = componentProfile u v from rfl, componentProfile_mass]
    linarith only [huv]
  have hcost : MathFleetCapacityProfiles.orderedEnergy quotientAdj a ≤
      (1 : ℝ)/25 := by
    rw [show a = componentProfile u v from rfl, componentProfile_energy]
    have hs : (u+v)^2 = ((241 : ℝ)/1000)^2 := by rw [huv]
    nlinarith only [hs, sq_nonneg (u-v)]
  obtain ⟨f, hf, hm, hQ⟩ :=
    MathFleetCapacityProfiles.exists_half_of_group_capacities
      MathFleetCanonicalVega.graph.Adj quotientAdj label w a hw ha hcap
      covers hmass hcost
  change MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph f ≤
    (1 : ℝ)/25 at hQ
  obtain ⟨I, j, hj, hI, hp, hE⟩ :=
    MathFleetFractionalRounding.half_to_mask MathFleetCanonicalVega.graph w f hf hm
  exact ⟨I, j, hj, hI, hp, by linarith only [hE, hQ]⟩

end MathFleetNatGroupVega
