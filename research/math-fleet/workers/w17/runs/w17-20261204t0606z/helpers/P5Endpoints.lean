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

namespace MathFleetWeightedMantel

open MathFleetFractionalRounding
open scoped BigOperators

/-- Ordered edge energy of a nonnegative weighting of a finite triangle-free graph. -/
theorem weighted_mantel {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    Q G f ≤ (∑ x, f x)^2 / 2 := by
  classical
  by_cases hU : (Finset.univ : Finset V).Nonempty
  · let d : V → ℝ := fun x => ∑ y, if G.Adj x y then f y else 0
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset V) d hU
    let g : V → ℝ := fun x => if G.Adj v x then 0 else f x
    let e : V → V → ℝ := fun x y => if G.Adj x y then g x * f y else 0
    have hg (x : V) : 0 ≤ g x := by
      by_cases h : G.Adj v x <;> simp [g, h, hf]
    have hterm (x y : V) : (if G.Adj x y then f x * f y else 0) ≤ e x y + e y x := by
      by_cases hxy : G.Adj x y
      · by_cases hx : G.Adj v x
        · have hy : ¬ G.Adj v y := hTF v x y hx hxy
          simp [e, g, hxy, hxy.symm, hx, hy, mul_comm]
        · by_cases hy : G.Adj v y
          · simp [e, g, hxy, hxy.symm, hx, hy, mul_comm]
          · simp only [e, g, if_pos hxy, if_pos hxy.symm, if_neg hx, if_neg hy]
            nlinarith only [mul_nonneg (hf x) (hf y)]
      · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
        simp [hxy, hyx, e]
    have hcov : Q G f ≤ (∑ x, ∑ y, e x y) + (∑ x, ∑ y, e y x) := by
      calc
        Q G f ≤ ∑ x, ∑ y, (e x y + e y x) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
        _ = _ := by simp only [Finset.sum_add_distrib]
    have hflip : (∑ x : V, ∑ y : V, e y x) = ∑ x : V, ∑ y : V, e x y :=
      Finset.sum_comm
    rw [hflip] at hcov
    have hrow (x : V) : (∑ y : V, e x y) = g x * d x := by
      dsimp only [e, d]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : G.Adj x y <;> simp [h]
    simp_rw [hrow] at hcov
    have hupper : (∑ x, g x * d x) ≤ (∑ x, g x) * d v := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hv x hx) (hg x)
    have hpart : (∑ x, g x) + d v = ∑ x, f x := by
      dsimp only [d]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : G.Adj v x <;> simp [g, h]
    rw [show (∑ x, g x) = (∑ x, f x) - d v by linarith only [hpart]] at hupper
    nlinarith only [hcov, hupper, sq_nonneg ((∑ x, f x) - 2*d v)]
  · have he : (Finset.univ : Finset V) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    simp [Q, he]

end MathFleetWeightedMantel


namespace MathFleetMantelGroups
open scoped BigOperators
open MathFleetCapacityProfiles
noncomputable section

variable {V K : Type} [Fintype V] [Fintype K]
variable [DecidableEq V] [DecidableEq K]

def classEnergy (G : SimpleGraph V) [DecidableRel G.Adj]
    (label : V → K) (f : V → ℝ) (i j : K) : ℝ :=
  groupPair label (fun u v => if G.Adj u v then f u*f v else 0) i j

def mantelEnergy (R : K → K → Prop) [DecidableRel R] (a : K → ℝ) : ℝ :=
  ∑ i : K, ∑ j : K,
    if R i j then (if i = j then a i*a j/2 else a i*a j) else 0

def natMantelScore (R : K → K → Prop) [DecidableRel R] (c : K → ℕ) : ℕ :=
  ∑ i : K, ∑ j : K,
    if R i j then (if i = j then c i*c j else 2*c i*c j) else 0

theorem classEnergy_sum
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (label : V → K) (f : V → ℝ) :
    (∑ i : K, ∑ j : K, classEnergy G label f i j) =
      MathFleetFractionalRounding.Q G f := by
  have h := sum_pair_fibers label
    (fun u v => if G.Adj u v then f u*f v else 0) (fun _ _ => (1 : ℝ))
  simpa only [classEnergy, one_mul, MathFleetFractionalRounding.Q] using h

theorem classEnergy_le_product
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (label : V → K) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (i j : K) :
    classEnergy G label f i j ≤ groupMass label f i*groupMass label f j := by
  rw [← groupPair_product]
  unfold classEnergy groupPair
  apply Finset.sum_le_sum
  intro u hu
  by_cases hi : label u = i
  · simp only [if_pos hi]
    apply Finset.sum_le_sum
    intro v hv
    by_cases hj : label v = j
    · simp only [if_pos hj]
      by_cases he : G.Adj u v
      · simp only [if_pos he, le_refl]
      · simp only [if_neg he]
        exact mul_nonneg (hf u) (hf v)
    · simp only [if_neg hj, le_refl]
  · simp only [if_neg hi, le_refl]

theorem classEnergy_eq_zero_of_not_relation
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : K → K → Prop) [DecidableRel R] (label : V → K) (f : V → ℝ)
    (hcover : ∀ u v, G.Adj u v → R (label u) (label v))
    (i j : K) (hij : ¬ R i j) :
    classEnergy G label f i j = 0 := by
  unfold classEnergy groupPair
  apply Finset.sum_eq_zero
  intro u hu
  by_cases hi : label u = i
  · simp only [if_pos hi]
    apply Finset.sum_eq_zero
    intro v hv
    by_cases hj : label v = j
    · have he : ¬ G.Adj u v := by
        intro he
        exact hij (by simpa only [hi, hj] using hcover u v he)
      simp only [if_pos hj, if_neg he]
    · simp only [if_neg hj]
  · simp only [if_neg hi]

theorem restriction_energy
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (label : V → K) (f : V → ℝ) (i : K) :
    MathFleetFractionalRounding.Q G
      (fun v => if label v = i then f v else 0) =
      classEnergy G label f i i := by
  unfold MathFleetFractionalRounding.Q classEnergy groupPair
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hi : label u = i
  · simp only [if_pos hi]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hj : label v = i <;> by_cases he : G.Adj u v <;>
      simp [hi, hj, he]
  · simp only [if_neg hi, zero_mul, ite_self, Finset.sum_const_zero]

theorem classEnergy_diag_le
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (label : V → K) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (i : K) :
    classEnergy G label f i i ≤ (groupMass label f i)^2/2 := by
  have hnonneg (v : V) : 0 ≤ (if label v = i then f v else 0) := by
    split_ifs <;> simp only [hf, le_refl]
  have h := MathFleetWeightedMantel.weighted_mantel G hTF
    (fun v => if label v = i then f v else 0) hnonneg
  rw [restriction_energy] at h
  exact h

/-- Off-diagonal class energies use the complete-product bound; each allowed
diagonal uses weighted Mantel on the restriction to that class. -/
theorem energy_le_mantelEnergy
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (R : K → K → Prop) [DecidableRel R] (label : V → K) (f : V → ℝ)
    (hf : ∀ v, 0 ≤ f v)
    (hcover : ∀ u v, G.Adj u v → R (label u) (label v)) :
    MathFleetFractionalRounding.Q G f ≤ mantelEnergy R (groupMass label f) := by
  rw [← classEnergy_sum G label f]
  unfold mantelEnergy
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  by_cases hr : R i j
  · simp only [if_pos hr]
    by_cases hij : i = j
    · subst j
      simpa [pow_two] using classEnergy_diag_le G hTF label f hf i
    · simp only [if_neg hij]
      exact classEnergy_le_product G label f hf i j
  · simp only [if_neg hr]
    exact (classEnergy_eq_zero_of_not_relation G R label f hcover i j hr).le

theorem exists_half_of_mantel_group_capacities
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (R : K → K → Prop) [DecidableRel R]
    (label : V → K) (w : V → ℝ) (a : K → ℝ)
    (hw : ∀ v, 0 ≤ w v) (ha : ∀ i, 0 ≤ a i)
    (hcap : ∀ i, a i ≤ groupMass label w i)
    (hcover : ∀ u v, G.Adj u v → R (label u) (label v))
    (hsum : (∑ i : K, a i) = (1 : ℝ)/2)
    (hcost : mantelEnergy R a ≤ (1 : ℝ)/25) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v : V, s v) = (1 : ℝ)/2 ∧
      MathFleetFractionalRounding.Q G s ≤ (1 : ℝ)/25 := by
  obtain ⟨s, hs, hmasses, hmass, _⟩ :=
    exists_fractional_profile G.Adj R label w a hw ha hcap hcover
  have h := energy_le_mantelEnergy G hTF R label s (fun v => (hs v).1) hcover
  have hmassfn : groupMass label s = a := funext hmasses
  rw [hmassfn] at h
  exact ⟨s, hs, hmass.trans hsum, h.trans hcost⟩

theorem mantelEnergy_nat_profile
    (R : K → K → Prop) [DecidableRel R] (c : K → ℕ) :
    mantelEnergy R (fun i => (c i : ℝ)/1000) =
      (natMantelScore R c : ℝ)/2000000 := by
  simp only [mantelEnergy, natMantelScore, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i = j
  · subst j
    by_cases hr : R i i <;> simp [hr] <;> ring
  · by_cases hr : R i j <;> simp [hr, hij] <;> ring

end
end MathFleetMantelGroups

namespace MathFleetNatProfiles
open scoped BigOperators

/-- Pooled groups may contain edges: the diagonal score receives the
triangle-free half-square bound instead of the full-square bound. -/
theorem sparse_mask_of_nat_mantel_group_profile
    {V K : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (R : K → K → Prop) [DecidableRel R]
    (label : V → K) (w : V → ℝ) (c : K → ℕ)
    (hw : ∀ v, 0 ≤ w v)
    (hcover : ∀ u v, G.Adj u v → R (label u) (label v))
    (hsum : (∑ k : K, c k) = 500)
    (hcost : MathFleetMantelGroups.natMantelScore R c ≤ 80000)
    (hcap : ∀ k, (c k : ℝ) ≤
      1000*MathFleetCapacityProfiles.groupMass label w k) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1 : ℝ)/2 ∧
      (1 : ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q G
        (fun v => if v ∈ I then w v else if v = j then
          (1 : ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  let a : K → ℝ := fun k => (c k : ℝ)/1000
  have ha (k : K) : 0 ≤ a k :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hacap (k : K) : a k ≤ MathFleetCapacityProfiles.groupMass label w k := by
    change (c k : ℝ)/1000 ≤ _
    apply (div_le_iff₀ (by norm_num : (0 : ℝ)<1000)).mpr
    simpa only [mul_comm] using hcap k
  have hsumR : (∑ k : K, (c k : ℝ)) = 500 := by exact_mod_cast hsum
  have hamass : (∑ k : K, a k) = (1 : ℝ)/2 := by
    dsimp only [a]
    rw [← Finset.sum_div, hsumR]
    norm_num
  have hcostR : (MathFleetMantelGroups.natMantelScore R c : ℝ) ≤ 80000 := by
    exact_mod_cast hcost
  have hacost : MathFleetMantelGroups.mantelEnergy R a ≤ (1 : ℝ)/25 := by
    rw [show a = (fun k => (c k : ℝ)/1000) from rfl,
      MathFleetMantelGroups.mantelEnergy_nat_profile]
    nlinarith only [hcostR]
  obtain ⟨f, hf, hm, hQ⟩ :=
    MathFleetMantelGroups.exists_half_of_mantel_group_capacities
      G hTF R label w a hw ha hacap hcover hamass hacost
  obtain ⟨I, j, hj, hI, hp, hE⟩ :=
    MathFleetFractionalRounding.half_to_mask G w f hf hm
  exact ⟨I, j, hj, hI, hp, by linarith only [hE, hQ]⟩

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


namespace MathFleetCapacityFill
open scoped BigOperators

/-- Interpolate between a prescribed baseline and coordinate capacities to
reach any intermediate total mass. The zero residual-capacity case is explicit. -/
theorem exists_allocation_between
    {K : Type} [Fintype K]
    (b x : K → ℝ) (m : ℝ)
    (hbx : ∀ k, b k ≤ x k)
    (hlo : (∑ k : K, b k) ≤ m)
    (hhi : m ≤ ∑ k : K, x k) :
    ∃ a : K → ℝ, (∀ k, b k ≤ a k ∧ a k ≤ x k) ∧
      (∑ k : K, a k) = m := by
  classical
  let B : ℝ := ∑ k : K, b k
  let X : ℝ := ∑ k : K, x k
  let S : ℝ := ∑ k : K, (x k-b k)
  change B ≤ m at hlo
  change m ≤ X at hhi
  have hS : S = X-B := by
    dsimp only [S, X, B]
    rw [Finset.sum_sub_distrib]
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg (fun k _ => sub_nonneg.mpr (hbx k))
  by_cases hz : S = 0
  · have hm : m = B := by linarith only [hS, hz, hlo, hhi]
    exact ⟨b, fun k => ⟨le_rfl, hbx k⟩, hm.symm⟩
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hz)
    let lam : ℝ := (m-B)/S
    have hlam0 : 0 ≤ lam :=
      div_nonneg (sub_nonneg.mpr hlo) hS0
    have hlam1 : lam ≤ 1 := by
      apply (div_le_one hSpos).mpr
      linarith only [hS, hhi]
    have hproduct : lam*S = m-B := div_mul_cancel₀ _ hz
    let a : K → ℝ := fun k => b k+lam*(x k-b k)
    have habounds (k : K) : b k ≤ a k ∧ a k ≤ x k := by
      have hgap : 0 ≤ x k-b k := sub_nonneg.mpr (hbx k)
      have hprod0 : 0 ≤ lam*(x k-b k) := mul_nonneg hlam0 hgap
      have hprod1 : lam*(x k-b k) ≤ x k-b k := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hlam1 hgap
      dsimp only [a]
      constructor <;> linarith only [hprod0, hprod1]
    have hmass : (∑ k : K, a k) = B+lam*S := by
      dsimp only [a]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine ⟨a, habounds, ?_⟩
    rw [hmass, hproduct]
    ring

/-- The same interpolation, exposing nonnegativity when the baseline is
nonnegative, is convenient for fractional graph allocations. -/
theorem exists_nonnegative_allocation_between
    {K : Type} [Fintype K]
    (b x : K → ℝ) (m : ℝ)
    (hb : ∀ k, 0 ≤ b k) (hbx : ∀ k, b k ≤ x k)
    (hlo : (∑ k : K, b k) ≤ m)
    (hhi : m ≤ ∑ k : K, x k) :
    ∃ a : K → ℝ, (∀ k, 0 ≤ a k ∧ b k ≤ a k ∧ a k ≤ x k) ∧
      (∑ k : K, a k) = m := by
  obtain ⟨a, ha, hm⟩ := exists_allocation_between b x m hbx hlo hhi
  exact ⟨a, fun k => ⟨(hb k).trans (ha k).1, (ha k).1, (ha k).2⟩, hm⟩

end MathFleetCapacityFill


namespace MathFleetP4
open scoped BigOperators

theorem univ_four : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide

theorem sum_four (f : Fin 4 → ℝ) :
    (∑ i : Fin 4, f i) = f 0+f 1+f 2+f 3 := by
  norm_num [univ_four, Fin.ext_iff] <;> ring

noncomputable def energy (a : Fin 4 → ℝ) : ℝ :=
  2*(a 0*a 1+a 1*a 2+a 2*a 3)

theorem energy_identity (a : Fin 4 → ℝ) :
    energy a = (a 0+a 1+a 2+a 3)^2/2 -
      (a 0+a 2-a 1-a 3)^2/2 - 2*a 0*a 3 := by
  unfold energy
  ring

theorem energy_le_endpoint_credit (a : Fin 4 → ℝ) (m t : ℝ)
    (ht : 0 ≤ t) (hm : (∑ i : Fin 4, a i) = m)
    (h0 : t ≤ a 0) (h3 : t ≤ a 3) :
    energy a ≤ m^2/2-2*t^2 := by
  have hp : t*t ≤ a 0*a 3 := by
    calc
      t*t ≤ a 0*t := mul_le_mul_of_nonneg_right h0 ht
      _ ≤ a 0*a 3 := mul_le_mul_of_nonneg_left h3 (ht.trans h0)
  have he := energy_identity a
  rw [sum_four] at hm
  rw [hm] at he
  nlinarith only [he, hp, sq_nonneg (a 0+a 2-a 1-a 3)]

theorem exists_endpoint_allocation (x : Fin 4 → ℝ) (m t : ℝ)
    (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t)
    (h0 : t ≤ x 0) (h3 : t ≤ x 3)
    (hlo : 2*t ≤ m) (hhi : m ≤ ∑ i : Fin 4, x i) :
    ∃ a : Fin 4 → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ x i) ∧
      (∑ i : Fin 4, a i) = m ∧ t ≤ a 0 ∧ t ≤ a 3 := by
  let b : Fin 4 → ℝ := ![t,0,0,t]
  have hb (i : Fin 4) : 0 ≤ b i := by
    fin_cases i
    · exact ht
    · exact le_rfl
    · exact le_rfl
    · exact ht
  have hbx (i : Fin 4) : b i ≤ x i := by
    fin_cases i
    · exact h0
    · exact hx 1
    · exact hx 2
    · exact h3
  have hbmass : (∑ i : Fin 4, b i) = 2*t := by
    rw [sum_four]
    change t+0+0+t = 2*t
    ring
  obtain ⟨a, ha, hm⟩ :=
    MathFleetCapacityFill.exists_nonnegative_allocation_between b x m hb hbx
      (by rw [hbmass]; exact hlo) hhi
  refine ⟨a, fun i => ⟨(ha i).1, (ha i).2.2⟩, hm, ?_, ?_⟩
  · exact (ha 0).2.1
  · exact (ha 3).2.1

end MathFleetP4

namespace MathFleetP4Vega
open scoped BigOperators
abbrev V := MathFleetVegaStructure.V

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def lowAdj (i j : Fin 7) : Prop :=
  i=6 ∨ j=6 ∨ (i=4 ∧ j=4) ∨
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2)

instance : DecidableRel lowAdj := by
  intro i j
  unfold lowAdj
  infer_instance

def lowLabel : V → Fin 7
  | Sum.inl i => ![6,1,3,5,0,2,6,6] i
  | Sum.inr i => ![6,6,5,6,6,4,6,4] i

theorem low_covers : ∀ u v : V, MathFleetCanonicalVega.graph.Adj u v →
    lowAdj (lowLabel u) (lowLabel v) := by decide

noncomputable def lowCaps (w : V → ℝ) : Fin 4 → ℝ := ![
  MathFleetCapacityProfiles.groupMass lowLabel w 0,
  MathFleetCapacityProfiles.groupMass lowLabel w 1,
  MathFleetCapacityProfiles.groupMass lowLabel w 2,
  MathFleetCapacityProfiles.groupMass lowLabel w 3]

noncomputable def lowAllocation (a : Fin 4 → ℝ) : Fin 7 → ℝ :=
  ![a 0,a 1,a 2,a 3,3/25,1/10,0]

theorem lowAllocation0 (a : Fin 4 → ℝ) : lowAllocation a 0 = a 0 := rfl
theorem lowAllocation1 (a : Fin 4 → ℝ) : lowAllocation a 1 = a 1 := rfl
theorem lowAllocation2 (a : Fin 4 → ℝ) : lowAllocation a 2 = a 2 := rfl
theorem lowAllocation3 (a : Fin 4 → ℝ) : lowAllocation a 3 = a 3 := rfl
theorem lowAllocation4 (a : Fin 4 → ℝ) : lowAllocation a 4 = 3/25 := rfl
theorem lowAllocation5 (a : Fin 4 → ℝ) : lowAllocation a 5 = 1/10 := rfl
theorem lowAllocation6 (a : Fin 4 → ℝ) : lowAllocation a 6 = 0 := rfl

theorem univ_seven : (Finset.univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} := by decide

theorem sum_seven (f : Fin 7 → ℝ) :
    (∑ i : Fin 7, f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  norm_num [univ_seven, Fin.ext_iff] <;> ring

theorem low_mass (a : Fin 4 → ℝ) :
    (∑ i : Fin 7, lowAllocation a i) = (∑ i : Fin 4, a i)+11/50 := by
  rw [sum_seven, MathFleetP4.sum_four]
  change a 0+a 1+a 2+a 3+3/25+1/10+0 = (a 0+a 1+a 2+a 3)+11/50
  ring

theorem low_energy (a : Fin 4 → ℝ) :
    MathFleetMantelGroups.mantelEnergy lowAdj (lowAllocation a) =
      MathFleetP4.energy a + 9/1250 := by
  simp only [MathFleetMantelGroups.mantelEnergy, sum_seven,
    lowAllocation0, lowAllocation1, lowAllocation2, lowAllocation3,
    lowAllocation4, lowAllocation5, lowAllocation6]
  norm_num [lowAdj, Fin.ext_iff, MathFleetP4.energy] <;> ring

theorem low_sparse (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h0 : (3:ℝ)/50 ≤ lowCaps w 0)
    (h3 : (3:ℝ)/50 ≤ lowCaps w 3)
    (hpath : (7:ℝ)/25 ≤ ∑ i : Fin 4, lowCaps w i)
    (hedge : (3:ℝ)/25 ≤ MathFleetCapacityProfiles.groupMass lowLabel w 4)
    (hisolate : (1:ℝ)/10 ≤ MathFleetCapacityProfiles.groupMass lowLabel w 5) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  have hx (i : Fin 4) : 0 ≤ lowCaps w i := by
    fin_cases i
    · exact MathFleetCapacityProfiles.groupMass_nonneg lowLabel w hw 0
    · exact MathFleetCapacityProfiles.groupMass_nonneg lowLabel w hw 1
    · exact MathFleetCapacityProfiles.groupMass_nonneg lowLabel w hw 2
    · exact MathFleetCapacityProfiles.groupMass_nonneg lowLabel w hw 3
  obtain ⟨a, ha, hm, he0, he3⟩ := MathFleetP4.exists_endpoint_allocation
    (lowCaps w) (7/25) (3/50) hx (by norm_num) h0 h3 (by norm_num) hpath
  have ha0 (i : Fin 7) : 0 ≤ lowAllocation a i := by
    fin_cases i
    · exact (ha 0).1
    · exact (ha 1).1
    · exact (ha 2).1
    · exact (ha 3).1
    · change (0:ℝ) ≤ 3/25
      norm_num
    · change (0:ℝ) ≤ 1/10
      norm_num
    · exact le_rfl
  have hcap (i : Fin 7) :
      lowAllocation a i ≤ MathFleetCapacityProfiles.groupMass lowLabel w i := by
    fin_cases i
    · exact (ha 0).2
    · exact (ha 1).2
    · exact (ha 2).2
    · exact (ha 3).2
    · exact hedge
    · exact hisolate
    · exact MathFleetCapacityProfiles.groupMass_nonneg lowLabel w hw 6
  have hmass : (∑ i : Fin 7, lowAllocation a i) = (1:ℝ)/2 := by
    rw [low_mass, hm]
    norm_num
  have hcost : MathFleetMantelGroups.mantelEnergy lowAdj (lowAllocation a) ≤
      (1:ℝ)/25 := by
    rw [low_energy]
    have hp := MathFleetP4.energy_le_endpoint_credit a (7/25) (3/50)
      (by norm_num) hm he0 he3
    norm_num at hp
    linarith only [hp]
  obtain ⟨f,hf,hfm,hfQ⟩ :=
    MathFleetMantelGroups.exists_half_of_mantel_group_capacities
      MathFleetCanonicalVega.graph MathFleetVegaStructure.adj_triangle_free
      lowAdj lowLabel w (lowAllocation a) hw ha0 hcap low_covers hmass hcost
  obtain ⟨I,j,hj,hI,hp,hQ⟩ :=
    MathFleetFractionalRounding.half_to_mask MathFleetCanonicalVega.graph w f hf hfm
  exact ⟨I,j,hj,hI,hp,by linarith only [hQ,hfQ]⟩

def highAdj (i j : Fin 6) : Prop :=
  i=5 ∨ j=5 ∨
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2)

instance : DecidableRel highAdj := by
  intro i j
  unfold highAdj
  infer_instance

def highLabel : V → Fin 6
  | Sum.inl i => ![1,5,5,5,0,0,4,1] i
  | Sum.inr i => ![5,5,5,2,1,5,2,3] i

theorem high_covers : ∀ u v : V, MathFleetCanonicalVega.graph.Adj u v →
    highAdj (highLabel u) (highLabel v) := by decide

noncomputable def highCaps (w : V → ℝ) : Fin 4 → ℝ := ![
  MathFleetCapacityProfiles.groupMass highLabel w 0,
  MathFleetCapacityProfiles.groupMass highLabel w 1,
  MathFleetCapacityProfiles.groupMass highLabel w 2,
  MathFleetCapacityProfiles.groupMass highLabel w 3]

noncomputable def highAllocation (a : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![a 0,a 1,a 2,a 3,9/50,0]

theorem highAllocation0 (a : Fin 4 → ℝ) : highAllocation a 0 = a 0 := rfl
theorem highAllocation1 (a : Fin 4 → ℝ) : highAllocation a 1 = a 1 := rfl
theorem highAllocation2 (a : Fin 4 → ℝ) : highAllocation a 2 = a 2 := rfl
theorem highAllocation3 (a : Fin 4 → ℝ) : highAllocation a 3 = a 3 := rfl
theorem highAllocation4 (a : Fin 4 → ℝ) : highAllocation a 4 = 9/50 := rfl
theorem highAllocation5 (a : Fin 4 → ℝ) : highAllocation a 5 = 0 := rfl

theorem univ_six : (Finset.univ : Finset (Fin 6)) = {0,1,2,3,4,5} := by decide

theorem sum_six (f : Fin 6 → ℝ) :
    (∑ i : Fin 6, f i) = f 0+f 1+f 2+f 3+f 4+f 5 := by
  norm_num [univ_six, Fin.ext_iff] <;> ring

theorem high_mass (a : Fin 4 → ℝ) :
    (∑ i : Fin 6, highAllocation a i) = (∑ i : Fin 4, a i)+9/50 := by
  rw [sum_six, MathFleetP4.sum_four]
  change a 0+a 1+a 2+a 3+9/50+0 = (a 0+a 1+a 2+a 3)+9/50
  ring

theorem high_energy (a : Fin 4 → ℝ) :
    MathFleetMantelGroups.mantelEnergy highAdj (highAllocation a) =
      MathFleetP4.energy a := by
  simp only [MathFleetMantelGroups.mantelEnergy, sum_six,
    highAllocation0, highAllocation1, highAllocation2, highAllocation3,
    highAllocation4, highAllocation5]
  norm_num [highAdj, Fin.ext_iff, MathFleetP4.energy] <;> ring

theorem high_sparse (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h0 : (3:ℝ)/40 ≤ highCaps w 0)
    (h3 : (3:ℝ)/40 ≤ highCaps w 3)
    (hpath : (8:ℝ)/25 ≤ ∑ i : Fin 4, highCaps w i)
    (hisolate : (9:ℝ)/50 ≤ MathFleetCapacityProfiles.groupMass highLabel w 4) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  have hx (i : Fin 4) : 0 ≤ highCaps w i := by
    fin_cases i
    · exact MathFleetCapacityProfiles.groupMass_nonneg highLabel w hw 0
    · exact MathFleetCapacityProfiles.groupMass_nonneg highLabel w hw 1
    · exact MathFleetCapacityProfiles.groupMass_nonneg highLabel w hw 2
    · exact MathFleetCapacityProfiles.groupMass_nonneg highLabel w hw 3
  obtain ⟨a, ha, hm, he0, he3⟩ := MathFleetP4.exists_endpoint_allocation
    (highCaps w) (8/25) (3/40) hx (by norm_num) h0 h3 (by norm_num) hpath
  have ha0 (i : Fin 6) : 0 ≤ highAllocation a i := by
    fin_cases i
    · exact (ha 0).1
    · exact (ha 1).1
    · exact (ha 2).1
    · exact (ha 3).1
    · change (0:ℝ) ≤ 9/50
      norm_num
    · exact le_rfl
  have hcap (i : Fin 6) :
      highAllocation a i ≤ MathFleetCapacityProfiles.groupMass highLabel w i := by
    fin_cases i
    · exact (ha 0).2
    · exact (ha 1).2
    · exact (ha 2).2
    · exact (ha 3).2
    · exact hisolate
    · exact MathFleetCapacityProfiles.groupMass_nonneg highLabel w hw 5
  have hmass : (∑ i : Fin 6, highAllocation a i) = (1:ℝ)/2 := by
    rw [high_mass, hm]
    norm_num
  have hcost : MathFleetMantelGroups.mantelEnergy highAdj (highAllocation a) ≤
      (1:ℝ)/25 := by
    rw [high_energy]
    have hp := MathFleetP4.energy_le_endpoint_credit a (8/25) (3/40)
      (by norm_num) hm he0 he3
    norm_num at hp
    linarith only [hp]
  obtain ⟨f,hf,hfm,hfQ⟩ :=
    MathFleetMantelGroups.exists_half_of_mantel_group_capacities
      MathFleetCanonicalVega.graph MathFleetVegaStructure.adj_triangle_free
      highAdj highLabel w (highAllocation a) hw ha0 hcap high_covers hmass hcost
  obtain ⟨I,j,hj,hI,hp,hQ⟩ :=
    MathFleetFractionalRounding.half_to_mask MathFleetCanonicalVega.graph w f hf hfm
  exact ⟨I,j,hj,hI,hp,by linarith only [hQ,hfQ]⟩

end MathFleetP4Vega

namespace MathFleetBipartiteReserve
open scoped BigOperators

/-- Any bound by complete cross-shore energy minus a missing-edge reserve
improves the usual half-square estimate by twice that reserve. -/
theorem energy_le_reserve (E X Y m reserve : ℝ)
    (hm : X+Y=m) (hcost : E ≤ 2*X*Y-2*reserve) :
    E ≤ m^2/2-2*reserve := by
  rw [← hm]
  nlinarith only [hcost, sq_nonneg (X-Y)]

/-- Nonnegative prescribed masses on any finite collection of missing
cross-pairs give a reusable lower bound for the removed products. -/
theorem energy_le_product_reserves
    {I : Type} [Fintype I]
    (E X Y m : ℝ) (a b r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (hra : ∀ i, r i ≤ a i) (hsb : ∀ i, s i ≤ b i)
    (hm : X+Y=m)
    (hcost : E ≤ 2*X*Y-2*(∑ i : I, a i*b i)) :
    E ≤ m^2/2-2*(∑ i : I, r i*s i) := by
  classical
  have hp (i : I) : r i*s i ≤ a i*b i := by
    calc
      r i*s i ≤ a i*s i := mul_le_mul_of_nonneg_right (hra i) (hs i)
      _ ≤ a i*b i := mul_le_mul_of_nonneg_left (hsb i) ((hr i).trans (hra i))
  have hsum : (∑ i : I, r i*s i) ≤ ∑ i : I, a i*b i :=
    Finset.sum_le_sum (fun i _ => hp i)
  apply energy_le_reserve E X Y m (∑ i : I, r i*s i) hm
  linarith only [hcost, hsum]

end MathFleetBipartiteReserve

namespace MathFleetP5
open scoped BigOperators

theorem univ_two : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
theorem sum_two (f : Fin 2 → ℝ) :
    (∑ i : Fin 2, f i) = f 0+f 1 := by
  norm_num [univ_two, Fin.ext_iff] <;> ring

theorem univ_five : (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
theorem sum_five (f : Fin 5 → ℝ) :
    (∑ i : Fin 5, f i) = f 0+f 1+f 2+f 3+f 4 := by
  norm_num [univ_five, Fin.ext_iff] <;> ring

noncomputable def energy (a : Fin 5 → ℝ) : ℝ :=
  2*(a 0*a 1+a 1*a 2+a 2*a 3+a 3*a 4)

theorem energy_cross_identity (a : Fin 5 → ℝ) :
    energy a = 2*(a 0+a 2+a 4)*(a 1+a 3) -
      2*(a 0*a 3+a 4*a 1) := by
  unfold energy
  ring

theorem energy_le_reserved (a r : Fin 5 → ℝ) (m : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hra : ∀ i, r i ≤ a i)
    (hm : (∑ i : Fin 5, a i) = m) :
    energy a ≤ m^2/2-2*(r 0*r 3+r 4*r 1) := by
  let u : Fin 2 → ℝ := ![a 0,a 4]
  let v : Fin 2 → ℝ := ![a 3,a 1]
  let p : Fin 2 → ℝ := ![r 0,r 4]
  let q : Fin 2 → ℝ := ![r 3,r 1]
  have hp (i : Fin 2) : 0 ≤ p i := by
    fin_cases i
    · exact hr 0
    · exact hr 4
  have hq (i : Fin 2) : 0 ≤ q i := by
    fin_cases i
    · exact hr 3
    · exact hr 1
  have hpu (i : Fin 2) : p i ≤ u i := by
    fin_cases i
    · exact hra 0
    · exact hra 4
  have hqv (i : Fin 2) : q i ≤ v i := by
    fin_cases i
    · exact hra 3
    · exact hra 1
  have hmass : (a 0+a 2+a 4)+(a 1+a 3) = m := by
    rw [sum_five] at hm
    linarith only [hm]
  have hcost : energy a ≤ 2*(a 0+a 2+a 4)*(a 1+a 3) -
      2*(∑ i : Fin 2, u i*v i) := by
    rw [sum_two]
    change energy a ≤ 2*(a 0+a 2+a 4)*(a 1+a 3) -
      2*(a 0*a 3+a 4*a 1)
    exact le_of_eq (energy_cross_identity a)
  have h := MathFleetBipartiteReserve.energy_le_product_reserves
    (energy a) (a 0+a 2+a 4) (a 1+a 3) m u v p q
    hp hq hpu hqv hmass hcost
  rw [sum_two] at h
  change energy a ≤ m^2/2-2*(r 0*r 3+r 4*r 1) at h
  exact h

end MathFleetP5

namespace MathFleetP5Vega
open scoped BigOperators
abbrev V := MathFleetVegaStructure.V
abbrev K := Fin 7

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Path positions are10,9,3,12,13; class5 is the independent isolate{1,2}. -/
def label : V → K
  | Sum.inl i => ![6,5,5,2,6,6,6,6] i
  | Sum.inr i => ![6,1,0,6,3,4,6,6] i

def quotientAdj (i j : K) : Prop :=
  i=6 ∨ j=6 ∨
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3)

instance : DecidableRel quotientAdj := by
  intro i j
  unfold quotientAdj
  infer_instance

theorem covers : ∀ u v : V, MathFleetCanonicalVega.graph.Adj u v →
    quotientAdj (label u) (label v) := by decide

def members : K → Finset V := ![
  {Sum.inr 2}, {Sum.inr 1}, {Sum.inl 3}, {Sum.inr 4}, {Sum.inr 5},
  {Sum.inl 1,Sum.inl 2},
  {Sum.inl 0,Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7,
   Sum.inr 0,Sum.inr 3,Sum.inr 6,Sum.inr 7}]

theorem label_fibers : ∀ k : K,
    Finset.univ.filter (fun v : V => label v=k) = members k := by decide

theorem groupMass_eq_sum_members (w : V → ℝ) (k : K) :
    MathFleetCapacityProfiles.groupMass label w k = ∑ v ∈ members k, w v := by
  classical
  unfold MathFleetCapacityProfiles.groupMass
  rw [← Finset.sum_filter, label_fibers]

theorem label_mass (w : V → ℝ) (k : Fin 6) :
    MathFleetCapacityProfiles.groupMass label w k.castSucc =
      ![w (Sum.inr 2),w (Sum.inr 1),w (Sum.inl 3),
        w (Sum.inr 4),w (Sum.inr 5),w (Sum.inl 1)+w (Sum.inl 2)] k := by
  fin_cases k <;>
    norm_num [groupMass_eq_sum_members, members, Fin.ext_iff,
      Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem mass0 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 0 = w (Sum.inr 2) := by
  simpa using label_mass w 0
theorem mass1 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 1 = w (Sum.inr 1) := by
  simpa using label_mass w 1
theorem mass2 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 2 = w (Sum.inl 3) := by
  simpa using label_mass w 2
theorem mass3 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 3 = w (Sum.inr 4) := by
  simpa using label_mass w 3
theorem mass4 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 4 = w (Sum.inr 5) := by
  simpa using label_mass w 4
theorem mass5 (w : V → ℝ) :
    MathFleetCapacityProfiles.groupMass label w 5 = w (Sum.inl 1)+w (Sum.inl 2) := by
  simpa using label_mass w 5

noncomputable def caps (w : V → ℝ) : Fin 5 → ℝ := ![
  MathFleetCapacityProfiles.groupMass label w 0,
  MathFleetCapacityProfiles.groupMass label w 1,
  MathFleetCapacityProfiles.groupMass label w 2,
  MathFleetCapacityProfiles.groupMass label w 3,
  MathFleetCapacityProfiles.groupMass label w 4]

theorem caps_mass (w : V → ℝ) :
    (∑ i : Fin 5, caps w i) =
      w (Sum.inr 2)+w (Sum.inr 1)+w (Sum.inl 3)+w (Sum.inr 4)+w (Sum.inr 5) := by
  rw [MathFleetP5.sum_five]
  change MathFleetCapacityProfiles.groupMass label w 0+
    MathFleetCapacityProfiles.groupMass label w 1+
    MathFleetCapacityProfiles.groupMass label w 2+
    MathFleetCapacityProfiles.groupMass label w 3+
    MathFleetCapacityProfiles.groupMass label w 4 = _
  rw [mass0,mass1,mass2,mass3,mass4]

noncomputable def allocation (a : Fin 5 → ℝ) : K → ℝ :=
  ![a 0,a 1,a 2,a 3,a 4,3/20,0]

theorem allocation0 (a : Fin 5 → ℝ) : allocation a 0 = a 0 := rfl
theorem allocation1 (a : Fin 5 → ℝ) : allocation a 1 = a 1 := rfl
theorem allocation2 (a : Fin 5 → ℝ) : allocation a 2 = a 2 := rfl
theorem allocation3 (a : Fin 5 → ℝ) : allocation a 3 = a 3 := rfl
theorem allocation4 (a : Fin 5 → ℝ) : allocation a 4 = a 4 := rfl
theorem allocation5 (a : Fin 5 → ℝ) : allocation a 5 = 3/20 := rfl
theorem allocation6 (a : Fin 5 → ℝ) : allocation a 6 = 0 := rfl

theorem allocation_mass (a : Fin 5 → ℝ) :
    (∑ i : K, allocation a i) = (∑ i : Fin 5, a i)+3/20 := by
  rw [MathFleetP4Vega.sum_seven, MathFleetP5.sum_five]
  change a 0+a 1+a 2+a 3+a 4+3/20+0 = (a 0+a 1+a 2+a 3+a 4)+3/20
  ring

theorem allocation_energy (a : Fin 5 → ℝ) :
    MathFleetMantelGroups.mantelEnergy quotientAdj (allocation a) =
      MathFleetP5.energy a := by
  simp only [MathFleetMantelGroups.mantelEnergy, MathFleetP4Vega.sum_seven,
    allocation0,allocation1,allocation2,allocation3,allocation4,allocation5,allocation6]
  norm_num [quotientAdj, Fin.ext_iff, MathFleetP5.energy] <;> ring

noncomputable def baseline : Fin 5 → ℝ := ![53/1000,97/1000,0,61/1000,78/1000]

theorem baseline_nonneg (i : Fin 5) : 0 ≤ baseline i := by
  fin_cases i
  · change (0:ℝ) ≤ 53/1000
    norm_num
  · change (0:ℝ) ≤ 97/1000
    norm_num
  · exact le_rfl
  · change (0:ℝ) ≤ 61/1000
    norm_num
  · change (0:ℝ) ≤ 78/1000
    norm_num

theorem baseline_mass : (∑ i : Fin 5, baseline i) = (289:ℝ)/1000 := by
  rw [MathFleetP5.sum_five]
  change (53:ℝ)/1000+97/1000+0+61/1000+78/1000 = 289/1000
  norm_num

theorem low_sparse_of_capacities (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h0 : (53:ℝ)/1000 ≤ caps w 0)
    (h1 : (97:ℝ)/1000 ≤ caps w 1)
    (h3 : (61:ℝ)/1000 ≤ caps w 3)
    (h4 : (78:ℝ)/1000 ≤ caps w 4)
    (hpath : (7:ℝ)/20 ≤ ∑ i : Fin 5, caps w i)
    (hisolate : (3:ℝ)/20 ≤ MathFleetCapacityProfiles.groupMass label w 5) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  have hx (i : Fin 5) : 0 ≤ caps w i := by
    fin_cases i
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 0
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 1
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 2
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 3
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 4
  have hbx (i : Fin 5) : baseline i ≤ caps w i := by
    fin_cases i
    · exact h0
    · exact h1
    · exact hx 2
    · exact h3
    · exact h4
  obtain ⟨a,ha,hm⟩ := MathFleetCapacityFill.exists_nonnegative_allocation_between
    baseline (caps w) (7/20) baseline_nonneg hbx
    (by rw [baseline_mass]; norm_num) hpath
  have ha0 (i : K) : 0 ≤ allocation a i := by
    fin_cases i
    · exact (ha 0).1
    · exact (ha 1).1
    · exact (ha 2).1
    · exact (ha 3).1
    · exact (ha 4).1
    · change (0:ℝ) ≤ 3/20
      norm_num
    · exact le_rfl
  have hcap (i : K) :
      allocation a i ≤ MathFleetCapacityProfiles.groupMass label w i := by
    fin_cases i
    · exact (ha 0).2.2
    · exact (ha 1).2.2
    · exact (ha 2).2.2
    · exact (ha 3).2.2
    · exact (ha 4).2.2
    · exact hisolate
    · exact MathFleetCapacityProfiles.groupMass_nonneg label w hw 6
  have hmass : (∑ i : K, allocation a i) = (1:ℝ)/2 := by
    rw [allocation_mass,hm]
    norm_num
  have hpathcost := MathFleetP5.energy_le_reserved a baseline (7/20)
    baseline_nonneg (fun i => (ha i).2.1) hm
  have hpathcost' : MathFleetP5.energy a ≤ (9913:ℝ)/250000 := by
    change MathFleetP5.energy a ≤ (7/20)^2/2 -
      2*((53/1000)*(61/1000)+(78/1000)*(97/1000)) at hpathcost
    norm_num at hpathcost
    exact hpathcost
  have hcost : MathFleetMantelGroups.mantelEnergy quotientAdj (allocation a) ≤
      (1:ℝ)/25 := by
    rw [allocation_energy]
    linarith only [hpathcost']
  obtain ⟨f,hf,hfm,hfQ⟩ :=
    MathFleetMantelGroups.exists_half_of_mantel_group_capacities
      MathFleetCanonicalVega.graph MathFleetVegaStructure.adj_triangle_free
      quotientAdj label w (allocation a) hw ha0 hcap covers hmass hcost
  obtain ⟨I,j,hj,hI,hp,hQ⟩ :=
    MathFleetFractionalRounding.half_to_mask MathFleetCanonicalVega.graph w f hf hfm
  exact ⟨I,j,hj,hI,hp,by linarith only [hQ,hfQ]⟩

/-- Six directly usable guards for the path10-9-3-12-13 and isolate{1,2}. -/
theorem low_sparse (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hisolate : (3:ℝ)/20 ≤ w (Sum.inl 1)+w (Sum.inl 2))
    (hpath : (7:ℝ)/20 ≤ w (Sum.inl 3)+w (Sum.inr 1)+
      w (Sum.inr 2)+w (Sum.inr 4)+w (Sum.inr 5))
    (h10 : (53:ℝ)/1000 ≤ w (Sum.inr 2))
    (h12 : (61:ℝ)/1000 ≤ w (Sum.inr 4))
    (h13 : (78:ℝ)/1000 ≤ w (Sum.inr 5))
    (h9 : (97:ℝ)/1000 ≤ w (Sum.inr 1)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  apply low_sparse_of_capacities w hw
  · change (53:ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w 0
    rw [mass0]
    exact h10
  · change (97:ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w 1
    rw [mass1]
    exact h9
  · change (61:ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w 3
    rw [mass3]
    exact h12
  · change (78:ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w 4
    rw [mass4]
    exact h13
  · rw [caps_mass]
    linarith only [hpath]
  · rw [mass5]
    exact hisolate

end MathFleetP5Vega
