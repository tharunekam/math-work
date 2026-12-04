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
  change MathFleetFractionalRounding.Q G f ≤ (1:ℝ)/25 at hQ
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


namespace MathFleetNatGroupBank
open scoped BigOperators
abbrev V := MathFleetVegaStructure.V
abbrev K := Fin 16

structure Code where
  label : V → K
  amount : K → ℕ
  edgeRows : K → ℕ

def relation (t : Code) (i j : K) : Prop :=
  (t.edgeRows i / 2^j.val) % 2 = 1

instance (t : Code) : DecidableRel (relation t) := by
  intro i j
  unfold relation
  infer_instance

def Valid (t : Code) : Prop :=
  (∀ u v : V, MathFleetVegaStructure.adj u v →
    relation t (t.label u) (t.label v)) ∧
  (∑ k : K, t.amount k) = 500 ∧
  (∑ k : K, ∑ l : K, if relation t k l then t.amount k*t.amount l else 0) ≤ 40000

set_option synthInstance.maxSize 1024 in
instance (t : Code) : Decidable (Valid t) := by
  letI d0 : Decidable (∀ u v : V, MathFleetVegaStructure.adj u v →
    relation t (t.label u) (t.label v)) := inferInstance
  letI d1 : Decidable ((∑ k : K, t.amount k) = 500) := inferInstance
  letI d2 : Decidable ((∑ k : K, ∑ l : K,
    if relation t k l then t.amount k*t.amount l else 0) ≤ 40000) := inferInstance
  unfold Valid
  infer_instance

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def code0 : Code where
  label
    | Sum.inl i => ![15,15,15,0,1,2,3,4] i
    | Sum.inr i => ![5,15,6,7,15,15,8,9] i
  amount := ![40,65,40,65,65,65,15,65,40,40,0,0,0,0,0,0]
  edgeRows := ![32792,32784,32768,32833,32835,33024,33176,33344,33376,33152,32768,32768,32768,32768,32768,65535]

private theorem code0_valid : Valid code0 := by decide

private def code1 : Code where
  label
    | Sum.inl i => ![15,15,0,1,2,15,3,15] i
    | Sum.inr i => ![4,15,5,6,15,7,15,8] i
  amount := ![34,84,84,2,51,59,101,51,34,0,0,0,0,0,0,0]
  edgeRows := ![32856,32776,32768,32931,32897,32840,33057,33048,32960,32768,32768,32768,32768,32768,32768,65535]

private theorem code1_valid : Valid code1 := by decide

private def code2 : Code where
  label
    | Sum.inl i => ![15,15,15,0,1,15,2,15] i
    | Sum.inr i => ![3,15,4,5,15,15,6,7] i
  amount := ![92,92,142,42,6,42,42,42,0,0,0,0,0,0,0,0]
  edgeRows := ![32772,32768,32785,32832,32868,32912,32920,32864,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code2_valid : Valid code2 := by decide

private def code3 : Code where
  label
    | Sum.inl i => ![15,15,15,0,15,0,15,15] i
    | Sum.inr i => ![1,15,2,3,15,4,5,15] i
  amount := ![116,81,123,101,73,6,0,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32768,32816,32808,32772,32770,32774,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code3_valid : Valid code3 := by decide

private def code4 : Code where
  label
    | Sum.inl i => ![15,15,15,0,1,2,3,4] i
    | Sum.inr i => ![15,5,15,6,15,7,6,15] i
  amount := ![11,21,61,61,21,111,126,88,0,0,0,0,0,0,0,0]
  edgeRows := ![32824,32816,32800,32897,32899,32775,32768,32792,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code4_valid : Valid code4 := by decide

private def code5 : Code where
  label
    | Sum.inl i => ![15,0,15,15,1,2,3,4] i
    | Sum.inr i => ![15,5,15,6,15,7,8,15] i
  amount := ![5,30,76,42,30,115,80,80,42,0,0,0,0,0,0,0]
  edgeRows := ![32846,32817,32801,32897,32898,32774,32769,32792,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code5_valid : Valid code5 := by decide

private def code6 : Code where
  label
    | Sum.inl i => ![0,15,15,15,1,2,3,4] i
    | Sum.inr i => ![5,15,6,15,7,15,15,8] i
  amount := ![85,6,1,57,58,85,93,43,72,0,0,0,0,0,0,0]
  edgeRows := ![32806,32913,32897,32832,32834,32769,32792,32774,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code6_valid : Valid code6 := by decide

private def code7 : Code where
  label
    | Sum.inl i => ![0,15,15,15,1,1,2,15] i
    | Sum.inr i => ![15,3,15,4,15,5,6,15] i
  amount := ![40,57,85,71,84,121,42,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32786,32777,32800,32770,32769,32772,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code7_valid : Valid code7 := by decide

private def code8 : Code where
  label
    | Sum.inl i => ![0,15,15,15,15,1,15,2] i
    | Sum.inr i => ![15,3,15,4,15,5,6,15] i
  amount := ![44,44,87,77,77,127,44,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32786,32777,32800,32770,32769,32772,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code8_valid : Valid code8 := by decide

private def code9 : Code where
  label
    | Sum.inl i => ![0,15,15,15,15,1,15,2] i
    | Sum.inr i => ![3,15,4,15,5,15,15,6] i
  amount := ![37,44,94,75,125,81,44,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32778,32801,32784,32769,32772,32770,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code9_valid : Valid code9 := by decide

private def code10 : Code where
  label
    | Sum.inl i => ![0,15,15,15,1,1,2,15] i
    | Sum.inr i => ![15,3,15,4,15,5,6,15] i
  amount := ![13,63,103,80,74,124,43,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32786,32777,32800,32770,32769,32772,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code10_valid : Valid code10 := by decide

private def code11 : Code where
  label
    | Sum.inl i => ![0,15,15,15,1,2,3,4] i
    | Sum.inr i => ![15,5,15,6,15,7,8,15] i
  amount := ![2,12,51,103,12,81,73,123,43,0,0,0,0,0,0,0]
  edgeRows := ![32838,32817,32801,32896,32898,32774,32769,32792,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code11_valid : Valid code11 := by decide

private def code12 : Code where
  label
    | Sum.inl i => ![0,15,15,15,1,2,3,4] i
    | Sum.inr i => ![15,5,15,6,15,7,8,15] i
  amount := ![2,12,51,95,20,81,73,123,43,0,0,0,0,0,0,0]
  edgeRows := ![32838,32817,32801,32896,32898,32774,32769,32792,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code12_valid : Valid code12 := by decide

private def code13 : Code where
  label
    | Sum.inl i => ![0,15,15,15,1,2,3,4] i
    | Sum.inr i => ![15,5,15,6,15,7,8,15] i
  amount := ![2,12,51,87,28,81,73,123,43,0,0,0,0,0,0,0]
  edgeRows := ![32838,32817,32801,32896,32898,32774,32769,32792,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code13_valid : Valid code13 := by decide

private def code14 : Code where
  label
    | Sum.inl i => ![0,15,15,15,1,2,3,4] i
    | Sum.inr i => ![15,5,15,6,15,7,8,15] i
  amount := ![2,12,51,79,36,81,73,123,43,0,0,0,0,0,0,0]
  edgeRows := ![32838,32817,32801,32896,32898,32774,32769,32792,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code14_valid : Valid code14 := by decide

private def code15 : Code where
  label
    | Sum.inl i => ![15,15,15,15,0,1,2,3] i
    | Sum.inr i => ![15,4,15,5,15,6,5,15] i
  amount := ![13,52,72,39,82,118,124,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32792,32784,32832,32833,32771,32768,32780,32768,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code15_valid : Valid code15 := by decide

private def code16 : Code where
  label
    | Sum.inl i => ![0,15,15,15,15,1,2,2] i
    | Sum.inr i => ![15,3,15,4,15,5,6,15] i
  amount := ![7,52,117,82,74,124,44,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32786,32777,32800,32770,32769,32772,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code16_valid : Valid code16 := by decide

private def code17 : Code where
  label
    | Sum.inl i => ![0,15,15,15,1,1,2,15] i
    | Sum.inr i => ![3,15,4,15,5,15,15,6] i
  amount := ![21,63,95,74,124,80,43,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32778,32801,32784,32769,32772,32770,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code17_valid : Valid code17 := by decide

private def code18 : Code where
  label
    | Sum.inl i => ![0,15,15,15,1,1,2,15] i
    | Sum.inr i => ![3,15,4,15,5,15,15,6] i
  amount := ![29,63,87,74,124,80,43,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32778,32801,32784,32769,32772,32770,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

private theorem code18_valid : Valid code18 := by decide

def codes : Fin 19 → Code := ![code0,code1,code2,code3,code4,code5,code6,code7,code8,code9,code10,code11,code12,code13,code14,code15,code16,code17,code18]

theorem codes_valid (i : Fin 19) : Valid (codes i) := by
  fin_cases i
  · exact code0_valid
  · exact code1_valid
  · exact code2_valid
  · exact code3_valid
  · exact code4_valid
  · exact code5_valid
  · exact code6_valid
  · exact code7_valid
  · exact code8_valid
  · exact code9_valid
  · exact code10_valid
  · exact code11_valid
  · exact code12_valid
  · exact code13_valid
  · exact code14_valid
  · exact code15_valid
  · exact code16_valid
  · exact code17_valid
  · exact code18_valid

theorem code_sparse (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (t : Code) (ht : Valid t)
    (hc : ∀ k : K, (t.amount k : ℝ) ≤
      1000*MathFleetCapacityProfiles.groupMass t.label w k) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  exact MathFleetNatProfiles.sparse_mask_of_nat_group_profile
    MathFleetCanonicalVega.graph (relation t) t.label w t.amount hw
    ht.1 ht.2.1 ht.2.2 hc

theorem bank_sparse (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h : ∃ i : Fin 19, ∀ k : K, ((codes i).amount k : ℝ) ≤
      1000*MathFleetCapacityProfiles.groupMass (codes i).label w k) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  obtain ⟨i,hi⟩ := h
  exact code_sparse w hw (codes i) (codes_valid i) hi

end MathFleetNatGroupBank

namespace MathFleetNatGroupBank
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def highGap0 : Code where
  label
    | Sum.inl i => ![3,15,15,15,0,0,1,3] i
    | Sum.inr i => ![15,15,15,2,3,15,2,4] i
  amount := ![85,170,66,94,85,0,0,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32776,32768,32792,32773,32772,32768,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

theorem highGap0_valid : Valid highGap0 := by decide

def highGap1 : Code where
  label
    | Sum.inl i => ![3,15,15,15,0,0,1,3] i
    | Sum.inr i => ![2,3,15,15,15,15,4,2] i
  amount := ![85,170,66,94,85,0,0,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32776,32768,32792,32773,32772,32768,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

theorem highGap1_valid : Valid highGap1 := by decide

def highGap2 : Code where
  label
    | Sum.inl i => ![0,0,15,15,15,3,3,1] i
    | Sum.inr i => ![15,15,15,3,2,15,4,2] i
  amount := ![85,170,66,94,85,0,0,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32776,32768,32792,32773,32772,32768,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

theorem highGap2_valid : Valid highGap2 := by decide

def highGap3 : Code where
  label
    | Sum.inl i => ![0,0,15,15,15,3,3,1] i
    | Sum.inr i => ![3,2,15,15,15,15,2,4] i
  amount := ![85,170,66,94,85,0,0,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32776,32768,32792,32773,32772,32768,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

theorem highGap3_valid : Valid highGap3 := by decide

def highGapCodes : Fin 4 → Code := ![highGap0,highGap1,highGap2,highGap3]

theorem highGapCodes_valid (k : Fin 4) : Valid (highGapCodes k) := by
  fin_cases k
  · exact highGap0_valid
  · exact highGap1_valid
  · exact highGap2_valid
  · exact highGap3_valid

 theorem highGap_sparse (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (k : Fin 4)
    (hc : ∀ i : K, ((highGapCodes k).amount i : ℝ) ≤
      1000*MathFleetCapacityProfiles.groupMass (highGapCodes k).label w i) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  exact code_sparse w hw (highGapCodes k) (highGapCodes_valid k) hc

end MathFleetNatGroupBank
