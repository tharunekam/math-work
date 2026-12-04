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

namespace MathFleetC5Baseline
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
abbrev C := Fin 5
abbrev K := Fin 7

def adj (i j : C) : Prop :=
  (i.val+1)%5 = j.val ∨ (j.val+1)%5 = i.val

instance : DecidableRel adj := fun i j => by unfold adj; infer_instance

theorem adj_symm : ∀ i j : C, adj i j ↔ adj j i := by decide
theorem adj_irrefl : ∀ i : C, ¬ adj i i := by decide

def graph : SimpleGraph C where
  Adj := adj
  symm := ⟨fun i j h => (adj_symm i j).mp h⟩
  loopless := ⟨adj_irrefl⟩

instance : DecidableRel graph.Adj :=
  fun i j => inferInstanceAs (Decidable (adj i j))

theorem triangle_free :
    ∀ i j k : C, graph.Adj i j → graph.Adj j k → ¬ graph.Adj i k := by decide

theorem univ_C : (Finset.univ : Finset C) = {0,1,2,3,4} := by decide
theorem univ_K : (Finset.univ : Finset K) = {0,1,2,3,4,5,6} := by decide

theorem sum_C (f : C → ℝ) :
    (∑ i : C, f i) = f 0+f 1+f 2+f 3+f 4 := by
  norm_num [univ_C, Fin.ext_iff] <;> ring

theorem sum_K (f : K → ℝ) :
    (∑ i : K, f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  norm_num [univ_K, Fin.ext_iff] <;> ring

theorem energy_formula (f : C → ℝ) :
    MathFleetFractionalRounding.Q graph f =
      2*(f 0*f 1+f 1*f 2+f 2*f 3+f 3*f 4+f 4*f 0) := by
  simp only [MathFleetFractionalRounding.Q, sum_C]
  norm_num [graph, adj] <;> ring

/-- C5 has five vertices of degree two, so a uniform baseline has a
linear cross term depending only on the mass of the residual allocation. -/
theorem baseline_expansion (b : ℝ) (g : C → ℝ) :
    MathFleetFractionalRounding.Q graph (fun i => b+g i) =
      10*b^2+4*b*(∑ i : C, g i)+MathFleetFractionalRounding.Q graph g := by
  simp only [energy_formula, sum_C]
  ring

/-- If every C5 class can accommodate m/7 and the total capacity is at least m,
a baseline plus a residual allocation has energy at most 20*m^2/49. -/
theorem exists_cycle_allocation
    (x : C → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hfloor : ∀ i, m/7 ≤ x i) (htotal : m ≤ ∑ i : C, x i) :
    ∃ f : C → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ x i) ∧
      (∑ i : C, f i) = m ∧
      MathFleetFractionalRounding.Q graph f ≤ ((20 : ℝ)/49)*m^2 := by
  let b : ℝ := m/7
  let r : ℝ := 2*m/7
  let y : C → ℝ := fun i => x i-b
  have hb : 0 ≤ b := div_nonneg hm (by norm_num)
  have hr : 0 ≤ r :=
    div_nonneg (mul_nonneg (by norm_num) hm) (by norm_num)
  have hy (i : C) : 0 ≤ y i := sub_nonneg.mpr (hfloor i)
  have hy_sum : (∑ i : C, y i) = (∑ i : C, x i)-5*b := by
    simp only [y,sum_C]
    ring
  have hr_cap : r ≤ ∑ i : C, y i := by
    rw [hy_sum]
    dsimp only [r, b]
    linarith only [htotal]
  have hunit (i : Unit) :
      r ≤ MathFleetCapacityProfiles.groupMass (fun _ : C => ()) y i := by
    cases i
    simpa [MathFleetCapacityProfiles.groupMass] using hr_cap
  obtain ⟨g, hg, _, hg_sum, _⟩ :=
    MathFleetCapacityProfiles.exists_fractional_profile
      graph.Adj (fun _ _ : Unit => True) (fun _ : C => ()) y (fun _ : Unit => r)
      hy (fun _ => hr) hunit (fun _ _ _ => True.intro)
  have hgsum : (∑ i : C, g i) = r := by simpa using hg_sum
  let f : C → ℝ := fun i => b+g i
  have hf (i : C) : 0 ≤ f i ∧ f i ≤ x i := by
    change 0 ≤ b+g i ∧ b+g i ≤ x i
    have hgi : g i ≤ x i-b := (hg i).2
    exact ⟨add_nonneg hb (hg i).1, by linarith only [hgi]⟩
  have hmass : (∑ i : C, f i) = m := by
    calc
      (∑ i : C, f i) = (∑ i : C, b)+(∑ i : C, g i) :=
        Finset.sum_add_distrib
      _ = 5*b+r := by rw [hgsum, sum_C]; ring
      _ = m := by dsimp only [b, r]; ring
  have hM := MathFleetWeightedMantel.weighted_mantel graph triangle_free g
    (fun i => (hg i).1)
  rw [hgsum] at hM
  have hbound :
      MathFleetFractionalRounding.Q graph f ≤ ((20 : ℝ)/49)*m^2 := by
    change MathFleetFractionalRounding.Q graph (fun i => b+g i) ≤ _
    rw [baseline_expansion, hgsum]
    dsimp only [b, r] at hM ⊢
    nlinarith only [hM]
  exact ⟨f, hf, hmass, hbound⟩

/-- An isolated allocation of at least187/1000 leaves a sufficiently small
cycle mass for the20/49 bound. The remaining hypotheses are linear capacities. -/
theorem exists_cycle_allocation_below_target
    (x : C → ℝ) (d : ℝ)
    (hdlo : (187 : ℝ)/1000 ≤ d) (hdhi : d ≤ (1 : ℝ)/2)
    (hfloor : ∀ i, ((1 : ℝ)/2-d)/7 ≤ x i)
    (htotal : (1 : ℝ)/2-d ≤ ∑ i : C, x i) :
    ∃ f : C → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ x i) ∧
      (∑ i : C, f i) = (1 : ℝ)/2-d ∧
      MathFleetFractionalRounding.Q graph f ≤ (1 : ℝ)/25 := by
  let m : ℝ := (1 : ℝ)/2-d
  have hm : 0 ≤ m := sub_nonneg.mpr hdhi
  have hmhi : m ≤ (313 : ℝ)/1000 := by
    dsimp only [m]
    linarith only [hdlo]
  obtain ⟨f, hf, hsum, hQ⟩ := exists_cycle_allocation x m hm hfloor htotal
  have hsquare :
      0 ≤ ((313 : ℝ)/1000-m)*((313 : ℝ)/1000+m) :=
    mul_nonneg (sub_nonneg.mpr hmhi) (add_nonneg (by norm_num) hm)
  exact ⟨f, hf, hsum, by nlinarith only [hQ, hsquare]⟩

/-- Five cycle classes, an isolated class5, and an unused class6.
Allowing all edges incident to the unused class makes finite cover checks simple. -/
def quotientAdj (i j : K) : Prop :=
  i = 6 ∨ j = 6 ∨
    (i.val < 5 ∧ j.val < 5 ∧
      ((i.val+1)%5 = j.val ∨ (j.val+1)%5 = i.val))

instance : DecidableRel quotientAdj := fun i j => by unfold quotientAdj; infer_instance

def embed (i : C) : K := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

noncomputable def allocation (f : C → ℝ) (d : ℝ) : K → ℝ :=
  ![f 0,f 1,f 2,f 3,f 4,d,0]

theorem allocation_sum (f : C → ℝ) (d : ℝ) :
    (∑ k : K, allocation f d k) = (∑ i : C, f i)+d := by
  rw [sum_K, sum_C]
  simp [allocation] <;> ring

theorem allocation_energy (f : C → ℝ) (d : ℝ) :
    MathFleetCapacityProfiles.orderedEnergy quotientAdj (allocation f d) =
      MathFleetFractionalRounding.Q graph f := by
  have h0 : allocation f d (0:K) = f 0 := rfl
  have h1 : allocation f d (1:K) = f 1 := rfl
  have h2 : allocation f d (2:K) = f 2 := rfl
  have h3 : allocation f d (3:K) = f 3 := rfl
  have h4 : allocation f d (4:K) = f 4 := rfl
  have h5 : allocation f d (5:K) = d := rfl
  have h6 : allocation f d (6:K) = 0 := rfl
  simp only [MathFleetCapacityProfiles.orderedEnergy,sum_K]
  rw [energy_formula]
  simp only [h0,h1,h2,h3,h4,h5,h6]
  norm_num [quotientAdj,Fin.ext_iff] <;> ring

/-- A finite edge-containment coloring into C5 plus an isolated class lifts the
seven linear sufficient guards to the exact ordinary sparse-half conclusion. -/
theorem sparse_mask_of_cycle_isolated_classes
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (label : V → K) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hcover : ∀ u v, G.Adj u v → quotientAdj (label u) (label v))
    (hdlo : (187 : ℝ)/1000 ≤ MathFleetCapacityProfiles.groupMass label w 5)
    (hdhi : MathFleetCapacityProfiles.groupMass label w 5 ≤ (1 : ℝ)/2)
    (hfloor : ∀ i : C, ((1 : ℝ)/2-
        MathFleetCapacityProfiles.groupMass label w 5)/7 ≤
      MathFleetCapacityProfiles.groupMass label w (embed i))
    (htotal : (1 : ℝ)/2-MathFleetCapacityProfiles.groupMass label w 5 ≤
      ∑ i : C, MathFleetCapacityProfiles.groupMass label w (embed i)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1 : ℝ)/2 ∧
      (1 : ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q G
        (fun v => if v ∈ I then w v else if v = j then
          (1 : ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  let x : C → ℝ := fun i => MathFleetCapacityProfiles.groupMass label w (embed i)
  let d : ℝ := MathFleetCapacityProfiles.groupMass label w 5
  obtain ⟨f, hf, hsum, hQ⟩ :=
    exists_cycle_allocation_below_target x d hdlo hdhi hfloor htotal
  let a : K → ℝ := allocation f d
  have hd0 : 0 ≤ d := MathFleetCapacityProfiles.groupMass_nonneg label w hw 5
  have ha (k : K) : 0 ≤ a k := by
    fin_cases k
    · simpa [a, allocation] using (hf 0).1
    · simpa [a, allocation] using (hf 1).1
    · simpa [a, allocation] using (hf 2).1
    · simpa [a, allocation] using (hf 3).1
    · simpa [a, allocation] using (hf 4).1
    · simpa [a, allocation] using hd0
    · simp [a, allocation]
  have hacap (k : K) : a k ≤ MathFleetCapacityProfiles.groupMass label w k := by
    fin_cases k
    · simpa [a, allocation, x, embed] using (hf 0).2
    · simpa [a, allocation, x, embed] using (hf 1).2
    · simpa [a, allocation, x, embed] using (hf 2).2
    · simpa [a, allocation, x, embed] using (hf 3).2
    · simpa [a, allocation, x, embed] using (hf 4).2
    · simp [a, allocation, d]
    · simpa [a, allocation] using
        MathFleetCapacityProfiles.groupMass_nonneg label w hw (6 : K)
  have hamass : (∑ k : K, a k) = (1 : ℝ)/2 := by
    rw [show a = allocation f d from rfl, allocation_sum, hsum]
    ring
  have hacost : MathFleetCapacityProfiles.orderedEnergy quotientAdj a ≤
      (1 : ℝ)/25 := by
    rw [show a = allocation f d from rfl, allocation_energy]
    exact hQ
  obtain ⟨s, hs, hsmass, hsenergy⟩ :=
    MathFleetCapacityProfiles.exists_half_of_group_capacities
      G.Adj quotientAdj label w a hw ha hacap hcover hamass hacost
  have hsQ : MathFleetFractionalRounding.Q G s ≤ (1 : ℝ)/25 := hsenergy
  obtain ⟨I, j, hj, hI, hcapacity, henergy⟩ :=
    MathFleetFractionalRounding.half_to_mask G w s hs hsmass
  exact ⟨I, j, hj, hI, hcapacity, by linarith only [henergy, hsQ]⟩

end MathFleetC5Baseline
