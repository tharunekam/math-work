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

namespace MathFleetNatProfiles
open scoped BigOperators

/-- Increasing an isolated coordinate of a verified half allocation and
proportionally shrinking its other coordinates preserves the half mass and
does not increase its ordered edge energy. All capacity conditions are linear. -/
theorem fractional_half_of_isolated_profile
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w p : V → ℝ) (j : V)
    (hw : ∀ v, 0 ≤ w v) (hp : ∀ v, 0 ≤ p v)
    (hpsum : (∑ v : V, p v) = (1 : ℝ)/2)
    (hpcost : MathFleetFractionalRounding.Q G p ≤ (1 : ℝ)/25)
    (hisolated : ∀ v, G.Adj j v → p v = 0)
    (hpj : p j < (1 : ℝ)/2)
    (hjlo : p j ≤ w j) (hjhi : w j ≤ (1 : ℝ)/2)
    (hcap : ∀ v, v ≠ j →
      p v*((1 : ℝ)/2-w j) ≤ ((1 : ℝ)/2-p j)*w v) :
    ∃ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ w v) ∧
      (∑ v : V, f v) = (1 : ℝ)/2 ∧
      MathFleetFractionalRounding.Q G f ≤ (1 : ℝ)/25 := by
  let a : ℝ := ((1 : ℝ)/2-w j)/((1 : ℝ)/2-p j)
  have hden : 0 < (1 : ℝ)/2-p j := sub_pos.mpr hpj
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hjhi) hden.le
  have ha1 : a ≤ 1 := by
    apply (div_le_one hden).mpr
    linarith only [hjlo]
  have hamass : a*((1 : ℝ)/2-p j) = (1 : ℝ)/2-w j :=
    div_mul_cancel₀ _ (ne_of_gt hden)
  let f : V → ℝ := fun v => if v = j then w j else a*p v
  have hf (v : V) : 0 ≤ f v ∧ f v ≤ w v := by
    by_cases hv : v = j
    · subst v
      simpa only [f, if_pos rfl] using And.intro (hw j) (le_refl (w j))
    · simp only [f, if_neg hv]
      refine ⟨mul_nonneg ha0 (hp v), ?_⟩
      have he :
          a*p v = (p v*((1 : ℝ)/2-w j))/((1 : ℝ)/2-p j) := by
        dsimp only [a]
        ring
      rw [he]
      apply (div_le_iff₀ hden).mpr
      simpa only [mul_comm] using hcap v hv
  have hpoint (v : V) :
      f v = a*p v+(if v = j then w j-a*p j else 0) := by
    by_cases hv : v = j
    · subst v
      simp [f] <;> ring
    · simp [f, hv]
  have hmass : (∑ v : V, f v) = (1 : ℝ)/2 := by
    calc
      (∑ v : V, f v) =
          a*(∑ v : V, p v)+(w j-a*p j) := by
        simp_rw [hpoint]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      _ = a*((1 : ℝ)/2-p j)+w j := by rw [hpsum]; ring
      _ = (1 : ℝ)/2 := by rw [hamass]; ring
  have hterm (u v : V) :
      (if G.Adj u v then f u*f v else 0) =
        (a*a)*(if G.Adj u v then p u*p v else 0) := by
    by_cases he : G.Adj u v
    · simp only [if_pos he]
      by_cases hu : u = j
      · subst u
        have hv : v ≠ j := by
          intro h
          subst v
          exact G.loopless.irrefl j he
        have hpv : p v = 0 := hisolated v he
        simp [f, hv, hpv]
      · by_cases hv : v = j
        · subst v
          have hpu : p u = 0 := hisolated u he.symm
          simp [f, hu, hpu]
        · simp only [f, if_neg hu, if_neg hv]
          ring
    · simp [he]
  have henergy : MathFleetFractionalRounding.Q G f =
      (a*a)*MathFleetFractionalRounding.Q G p := by
    simp only [MathFleetFractionalRounding.Q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    exact hterm u v
  have hasq : a*a ≤ 1 := by
    calc
      a*a ≤ a*1 := mul_le_mul_of_nonneg_left ha1 ha0
      _ ≤ 1 := by simpa only [mul_one] using ha1
  have hbound : MathFleetFractionalRounding.Q G f ≤ (1 : ℝ)/25 := by
    rw [henergy]
    calc
      (a*a)*MathFleetFractionalRounding.Q G p ≤ (a*a)*((1 : ℝ)/25) :=
        mul_le_mul_of_nonneg_left hpcost (mul_self_nonneg a)
      _ ≤ (1 : ℝ)/25 := by linarith only [hasq]
  exact ⟨f, hf, hmass, hbound⟩

theorem sparse_mask_of_isolated_profile
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w p : V → ℝ) (j : V)
    (hw : ∀ v, 0 ≤ w v) (hp : ∀ v, 0 ≤ p v)
    (hpsum : (∑ v : V, p v) = (1 : ℝ)/2)
    (hpcost : MathFleetFractionalRounding.Q G p ≤ (1 : ℝ)/25)
    (hisolated : ∀ v, G.Adj j v → p v = 0)
    (hpj : p j < (1 : ℝ)/2)
    (hjlo : p j ≤ w j) (hjhi : w j ≤ (1 : ℝ)/2)
    (hcap : ∀ v, v ≠ j →
      p v*((1 : ℝ)/2-w j) ≤ ((1 : ℝ)/2-p j)*w v) :
    ∃ (I : Finset V) (k : V), k ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1 : ℝ)/2 ∧
      (1 : ℝ)/2-(∑ v ∈ I, w v) ≤ w k ∧
      25*MathFleetFractionalRounding.Q G
        (fun v => if v ∈ I then w v else if v = k then
          (1 : ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  obtain ⟨f, hf, hm, hQ⟩ := fractional_half_of_isolated_profile
    G w p j hw hp hpsum hpcost hisolated hpj hjlo hjhi hcap
  obtain ⟨I, k, hk, hI, hcapacity, henergy⟩ :=
    MathFleetFractionalRounding.half_to_mask G w f hf hm
  exact ⟨I, k, hk, hI, hcapacity, by linarith only [henergy, hQ]⟩

/-- Integer-profile version. The denominator is fixed at 1000 to match the
existing profile certificates; the new capacity guards use no division. -/
theorem sparse_mask_of_isolated_nat_profile
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (c : V → ℕ) (j : V)
    (hw : ∀ v, 0 ≤ w v)
    (hsum : (∑ v : V, c v) = 500)
    (hcost : (∑ u : V, ∑ v : V,
      if G.Adj u v then c u*c v else 0) ≤ 40000)
    (hisolated : ∀ v, G.Adj j v → c v = 0)
    (hcj : c j < 500)
    (hjlo : (c j : ℝ) ≤ 1000*w j) (hjhi : w j ≤ (1 : ℝ)/2)
    (hcap : ∀ v, v ≠ j →
      (c v : ℝ)*((1 : ℝ)/2-w j) ≤ (500-(c j : ℝ))*w v) :
    ∃ (I : Finset V) (k : V), k ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1 : ℝ)/2 ∧
      (1 : ℝ)/2-(∑ v ∈ I, w v) ≤ w k ∧
      25*MathFleetFractionalRounding.Q G
        (fun v => if v ∈ I then w v else if v = k then
          (1 : ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  let p : V → ℝ := fun v => (c v : ℝ)/1000
  have hp (v : V) : 0 ≤ p v :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hsumR : (∑ v : V, (c v : ℝ)) = 500 := by exact_mod_cast hsum
  have hmass : (∑ v : V, p v) = (1 : ℝ)/2 := by
    dsimp only [p]
    rw [← Finset.sum_div, hsumR]
    norm_num
  have hcostR : (∑ u : V, ∑ v : V,
      if G.Adj u v then (c u : ℝ)*(c v : ℝ) else 0) ≤ 40000 := by
    exact_mod_cast hcost
  have henergy : MathFleetFractionalRounding.Q G p =
      (∑ u : V, ∑ v : V,
        if G.Adj u v then (c u : ℝ)*(c v : ℝ) else 0)/1000000 := by
    simp only [MathFleetFractionalRounding.Q, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : G.Adj u v
    · simp only [h, if_true, p]
      ring
    · simp [h]
  have hbound : MathFleetFractionalRounding.Q G p ≤ (1 : ℝ)/25 := by
    rw [henergy]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ)<1000000)).mpr
    norm_num
    exact hcostR
  have hpisolated (v : V) (hv : G.Adj j v) : p v = 0 := by
    simp [p, hisolated v hv]
  have hpj : p j < (1 : ℝ)/2 := by
    have h : (c j : ℝ) < 500 := by exact_mod_cast hcj
    dsimp only [p]
    linarith only [h]
  have hlo : p j ≤ w j := by
    dsimp only [p]
    linarith only [hjlo]
  have hpcap (v : V) (hv : v ≠ j) :
      p v*((1 : ℝ)/2-w j) ≤ ((1 : ℝ)/2-p j)*w v := by
    dsimp only [p]
    nlinarith only [hcap v hv]
  exact sparse_mask_of_isolated_profile G w p j hw hp hmass hbound
    hpisolated hpj hlo hjhi hpcap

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


namespace MathFleetNatVega
open scoped BigOperators
abbrev V := MathFleetVegaStructure.V
abbrev graph := MathFleetCanonicalVega.graph

def profile : V → ℕ
  | Sum.inl i => ![0,0,0,0,61,0,0,32] i
  | Sum.inr i => ![67,100,0,187,0,53,0,0] i

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem profile_mass : (∑ v : V, profile v) = 500 := by decide

theorem profile_energy : (∑ u : V, ∑ v : V,
    if MathFleetVegaStructure.adj u v then profile u*profile v else 0) ≤ 40000 := by
  decide

/-- Six explicit capacity bounds imply the fixed integer allocation fits. -/
theorem profile_fits (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h4 : 61 ≤ 1000*w (Sum.inl 4))
    (h7 : 32 ≤ 1000*w (Sum.inl 7))
    (h8 : 67 ≤ 1000*w (Sum.inr 0))
    (h9 : 100 ≤ 1000*w (Sum.inr 1))
    (h11 : 187 ≤ 1000*w (Sum.inr 3))
    (h13 : 53 ≤ 1000*w (Sum.inr 5)) :
    ∀ v, (profile v : ℝ) ≤ 1000*w v := by
  intro v
  have hv := hw v
  rcases v with i | i
  · fin_cases i <;> norm_num [profile] <;> first | assumption | linarith only [hv]
  · fin_cases i <;> norm_num [profile] <;> first | assumption | linarith only [hv]

theorem profile_sparse (w : V → ℝ)
    (hcap : ∀ v, (profile v : ℝ) ≤ 1000*w v) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  exact MathFleetNatProfiles.sparse_mask_of_nat_profile
    graph w profile profile_mass profile_energy hcap

end MathFleetNatVega


namespace MathFleetNatVega

theorem profile_isolated : ∀ v : V,
    MathFleetVegaStructure.adj (Sum.inr 3) v → profile v = 0 := by decide

def RayRegion (w : V → ℝ) : Prop :=
  187 ≤ 1000*w (Sum.inr 3) ∧ w (Sum.inr 3) ≤ 1/2 ∧
  61 ≤ 626*w (Sum.inl 4)+122*w (Sum.inr 3) ∧
  32 ≤ 626*w (Sum.inl 7)+64*w (Sum.inr 3) ∧
  67 ≤ 626*w (Sum.inr 0)+134*w (Sum.inr 3) ∧
  100 ≤ 626*w (Sum.inr 1)+200*w (Sum.inr 3) ∧
  53 ≤ 626*w (Sum.inr 5)+106*w (Sum.inr 3)

theorem ray_profile_fits (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hr : RayRegion w) :
    ∀ v, v ≠ Sum.inr 3 →
      (profile v : ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤
        (500-(profile (Sum.inr 3):ℝ))*w v := by
  rcases hr with ⟨h11,hhi,h4,h7,h8,h9,h13⟩
  intro v hv
  rcases v with i | i
  · fin_cases i
    · change ((0:ℕ):ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inl 0)
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hw (Sum.inl 0))
    · change ((0:ℕ):ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inl 1)
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hw (Sum.inl 1))
    · change ((0:ℕ):ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inl 2)
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hw (Sum.inl 2))
    · change ((0:ℕ):ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inl 3)
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hw (Sum.inl 3))
    · change (61:ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inl 4)
      linarith only [h4]
    · change ((0:ℕ):ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inl 5)
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hw (Sum.inl 5))
    · change ((0:ℕ):ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inl 6)
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hw (Sum.inl 6))
    · change (32:ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inl 7)
      linarith only [h7]
  · fin_cases i
    · change (67:ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inr 0)
      linarith only [h8]
    · change (100:ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inr 1)
      linarith only [h9]
    · change ((0:ℕ):ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inr 2)
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hw (Sum.inr 2))
    · exact (hv rfl).elim
    · change ((0:ℕ):ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inr 4)
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hw (Sum.inr 4))
    · change (53:ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inr 5)
      linarith only [h13]
    · change ((0:ℕ):ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inr 6)
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hw (Sum.inr 6))
    · change ((0:ℕ):ℝ)*((1:ℝ)/2-w (Sum.inr 3)) ≤ (500-(187:ℝ))*w (Sum.inr 7)
      simp only [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (hw (Sum.inr 7))


theorem ray_profile_sparse (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hr : RayRegion w) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  apply MathFleetNatProfiles.sparse_mask_of_isolated_nat_profile
    graph w profile (Sum.inr 3) hw profile_mass profile_energy
    profile_isolated (by decide)
  · simpa [profile] using hr.1
  · exact hr.2.1
  · exact ray_profile_fits w hw hr

end MathFleetNatVega
