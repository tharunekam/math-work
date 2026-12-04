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


namespace MathFleetLocalProfileCover
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A weak linear region with an exact two-profile cover. -/
def Region (w : Fin 16 → ℝ) : Prop :=
  (w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15) ≤ (0:ℝ) ∧
  (-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15)) ≤ (0:ℝ) ∧
  (-(w 0) + -(w 1) + -(w 2) + w 8) ≤ (0:ℝ) ∧
  (w 0 + w 1 + w 7 + w 9) ≤ (5429/25000:ℝ) ∧
  (w 0 + w 1 + w 12) ≤ (5429/25000:ℝ) ∧
  (w 1 + w 10 + w 12) ≤ (5429/25000:ℝ) ∧
  (w 2 + w 9 + w 13) ≤ (5429/25000:ℝ) ∧
  (w 3 + w 5 + w 11 + w 14) ≤ (5429/25000:ℝ) ∧
  (w 5 + w 6 + w 11 + w 14) ≤ (5429/25000:ℝ) ∧
  (w 12 + w 15) ≤ (5429/25000:ℝ) ∧
  ((1/2:ℝ)*w 0 + w 9 + w 14) ≤ (3/20:ℝ) ∧
  (w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14) ≤ (1/2:ℝ) ∧
  (w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13) ≤ (40651/350000:ℝ) ∧
  ((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9)) ≤ (-83343/475000:ℝ) ∧
  (-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12)) ≤ (-1/2:ℝ) ∧
  ((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14) ≤ (-118727/1700000:ℝ)

def Cap0 (w : Fin 16 → ℝ) : Prop :=
  61 ≤ 1000*w 4 ∧ 32 ≤ 1000*w 7 ∧ 67 ≤ 1000*w 8 ∧ 100 ≤ 1000*w 9 ∧ 187 ≤ 1000*w 11 ∧ 53 ≤ 1000*w 13

def Cap1 (w : Fin 16 → ℝ) : Prop :=
  10 ≤ 1000*w 3 ∧ 49 ≤ 1000*w 4 ∧ 10 ≤ 1000*w 6 ∧ 25 ≤ 1000*w 7 ∧ 61 ≤ 1000*w 8 ∧ 101 ≤ 1000*w 9 ∧ 183 ≤ 1000*w 11 ∧ 61 ≤ 1000*w 13

private theorem leaf_2 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 3) ≤ (1/100:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((5150000/2627:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (12825000/2627:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (6075000/2627:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (3375000/2627:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (9450000/2627:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (4225000/2627:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (6075000/2627:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (3375000/2627:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (3375000/2627:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (11900000/2627:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (5225000/2627:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (4225000/2627:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (8525000/2627:ℝ)*((61/1000:ℝ)-(w 4)) + (4300000/2627:ℝ)*((1/100:ℝ)-(w 3)) + (25000/37:ℝ)*((0:ℝ)-(-(w 5))) + (4225000/2627:ℝ)*((1/5:ℝ)-(w 11)))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11))))
  have ht : t = (-8525000/2627:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_3 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 4) ≤ (49/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((275000/3897:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (1287500/7361:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (612500/7361:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (25000/22083:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (1000000/22083:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (2862500/22083:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (7675000/66249:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (612500/7361:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (1000000/22083:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (1000000/22083:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (10675000/66249:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (4750000/66249:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (3837500/66249:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (7675000/66249:ℝ)*((49/1000:ℝ)-(w 4)) + (612500/7361:ℝ)*((0:ℝ)-(-(w 5))) + (3837500/66249:ℝ)*((0:ℝ)-(-(w 14))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 14)))))
  have ht : t = (-7675000/66249:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_4 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 6) ≤ (1/100:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((5150000/2627:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (12825000/2627:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (6075000/2627:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (3375000/2627:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (9450000/2627:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (8525000/2627:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (25000/37:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (3375000/2627:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (3375000/2627:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (11900000/2627:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (5225000/2627:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (4225000/2627:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (8525000/2627:ℝ)*((61/1000:ℝ)-(w 4)) + (4300000/2627:ℝ)*((1/100:ℝ)-(w 6)) + (25000/37:ℝ)*((0:ℝ)-(-(w 5))) + (4225000/2627:ℝ)*((1/5:ℝ)-(w 11)))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11))))
  have ht : t = (-8525000/2627:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_5 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 7) ≤ (1/40:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((650000/16807:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (25000/16807:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (1275000/16807:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (25000/343:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (25000/16807:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (1250000/16807:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (650000/16807:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (275000/2401:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (25000/16807:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (50000/16807:ℝ)*((3/20:ℝ)-((1/2:ℝ)*w 0 + w 9 + w 14)) + (100000/2401:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (1300000/16807:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (625000/16807:ℝ)*((61/1000:ℝ)-(w 4)) + (1950000/16807:ℝ)*((1/40:ℝ)-(w 7)) + (1950000/16807:ℝ)*((0:ℝ)-(-(w 5))) + (1325000/16807:ℝ)*((0:ℝ)-(-(w 14))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h10))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 14)))))
  have ht : t = (-650000/16807:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_6 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 8) ≤ (61/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((8500000/1431443:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (8500000/1431443:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (8500000/1431443:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (8500000/1431443:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (22950000/1431443:ℝ)*((3/20:ℝ)-((1/2:ℝ)*w 0 + w 9 + w 14)) + (80750000/4294329:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (8500000/1431443:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (11900000/4294329:ℝ)*((-118727/1700000:ℝ)-((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14)) + (8500000/1431443:ℝ)*((61/1000:ℝ)-(w 4)) + (131750000/4294329:ℝ)*((61/1000:ℝ)-(w 8)) + (11475000/1431443:ℝ)*((1/5:ℝ)-(w 11)) + (80750000/4294329:ℝ)*((0:ℝ)-(-(w 14))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h5)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h10))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h15))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11)))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 14)))))
  have ht : t = (-8500000/1431443:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_7 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 9) ≤ (101/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((10000/409:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (77500/409:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (52500/5317:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (10000/409:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (182500/5317:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (20000/409:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (10000/409:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (10000/409:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (1085000/5317:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (47500/409:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (20000/409:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (20000/409:ℝ)*((61/1000:ℝ)-(w 4)) + (695000/5317:ℝ)*((101/1000:ℝ)-(w 9)) + (20000/409:ℝ)*((1/5:ℝ)-(w 11)))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11))))
  have ht : t = (-20000/409:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_8 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 11) ≤ (183/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((1868300000/12212393:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (733125000/12212393:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (1699150000/12212393:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (733125000/12212393:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (1364675000/12212393:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (2097800000/12212393:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (1135175000/12212393:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (800700000/12212393:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (1469650000/12212393:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (1695750000/12212393:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (1469650000/12212393:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (1067600000/12212393:ℝ)*((-118727/1700000:ℝ)-((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14)) + (402050000/12212393:ℝ)*((61/1000:ℝ)-(w 4)) + (2604825000/12212393:ℝ)*((183/1000:ℝ)-(w 11)) + (733125000/12212393:ℝ)*((0:ℝ)-(-(w 5))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h15))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5)))))
  have ht : t = (-1135175000/12212393:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_9 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 13) ≤ (61/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((12500/117:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (12500/117:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (12500/117:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (12500/117:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (12500/117:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (12500/117:ℝ)*((61/1000:ℝ)-(w 4)) + (12500/117:ℝ)*((61/1000:ℝ)-(w 13)) + (12500/117:ℝ)*((0:ℝ)-(-(w 5))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5)))))
  have ht : t = (-12500/117:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_10 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 7) ≤ (4/125:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((5000:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (2500:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (2500:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (7500:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (7500:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (2500:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (7500:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (7500:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (10000:ℝ)*((4/125:ℝ)-(w 7)) + (10000:ℝ)*((0:ℝ)-(-(w 5))) + (2500:ℝ)*((1/5:ℝ)-(w 11)) + (2500:ℝ)*((0:ℝ)-(-(w 14))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11)))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 14)))))
  have ht : t = (-2500:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_11 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 8) ≤ (67/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((221000000/28212797:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (221000000/28212797:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (442000000/28212797:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (204000000/28212797:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (221000000/28212797:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (442000000/28212797:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (300050000/28212797:ℝ)*((3/20:ℝ)-((1/2:ℝ)*w 0 + w 9 + w 14)) + (238000000/28212797:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (726750000/28212797:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (459000000/28212797:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (222700000/28212797:ℝ)*((-118727/1700000:ℝ)-((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14)) + (1185750000/28212797:ℝ)*((67/1000:ℝ)-(w 8)) + (459000000/28212797:ℝ)*((0:ℝ)-(-(w 1))) + (221000000/28212797:ℝ)*((0:ℝ)-(-(w 5))) + (405025000/28212797:ℝ)*((1/5:ℝ)-(w 11)) + (12750000/688117:ℝ)*((0:ℝ)-(-(w 14))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h10))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h15))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 1))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11)))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 14)))))
  have ht : t = (-221000000/28212797:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_12 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 9) ≤ (1/10:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((975000/30259:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (9100000/30259:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (200000/30259:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (1950000/30259:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (200000/30259:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (975000/30259:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (1950000/30259:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (10850000/30259:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (6175000/30259:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (2925000/30259:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (6950000/30259:ℝ)*((1/10:ℝ)-(w 9)) + (1950000/30259:ℝ)*((0:ℝ)-(-(w 1))) + (975000/30259:ℝ)*((0:ℝ)-(-(w 5))) + (975000/30259:ℝ)*((0:ℝ)-(-(w 6))) + (1950000/30259:ℝ)*((1/5:ℝ)-(w 11)))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 1))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 6))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11))))
  have ht : t = (-975000/30259:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_13 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 11) ≤ (187/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((399500000/298751:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (199750000/298751:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (517437500/298751:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (199750000/298751:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (345312500/298751:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (545062500/298751:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (199750000/298751:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (201025000/298751:ℝ)*((3/20:ℝ)-((1/2:ℝ)*w 0 + w 9 + w 14)) + (27625000/298751:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (371875000/298751:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (545062500/298751:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (371875000/298751:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (170850000/298751:ℝ)*((-118727/1700000:ℝ)-((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14)) + (672137500/298751:ℝ)*((187/1000:ℝ)-(w 11)) + (199750000/298751:ℝ)*((0:ℝ)-(-(w 5))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h10))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h15))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5)))))
  have ht : t = (-199750000/298751:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_14 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 13) ≤ (53/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((658750000/28779:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (146625000/9593:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (146625000/9593:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (221000000/28779:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (403750000/28779:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (146625000/9593:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (221000000/28779:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (366350000/28779:ℝ)*((3/20:ℝ)-((1/2:ℝ)*w 0 + w 9 + w 14)) + (476000000/28779:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (403750000/28779:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (85000000/9593:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (292400000/28779:ℝ)*((-118727/1700000:ℝ)-((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14)) + (660875000/28779:ℝ)*((53/1000:ℝ)-(w 13)) + (257125000/28779:ℝ)*((0:ℝ)-(-(w 1))) + (146625000/9593:ℝ)*((0:ℝ)-(-(w 5))) + (693175000/28779:ℝ)*((1/5:ℝ)-(w 11)))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h10))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h15))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 1))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11))))
  have ht : t = (-146625000/9593:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

theorem region_covered (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1) : Cap0 w ∨ Cap1 w := by
  by_cases h4 : 61 ≤ 1000*w 4
  · left
    refine ⟨h4,?_,?_,?_,?_,?_⟩
    · by_contra hbad
      apply leaf_10 w hr hw hu hs
      linarith only [hbad]
    · by_contra hbad
      apply leaf_11 w hr hw hu hs
      linarith only [hbad]
    · by_contra hbad
      apply leaf_12 w hr hw hu hs
      linarith only [hbad]
    · by_contra hbad
      apply leaf_13 w hr hw hu hs
      linarith only [hbad]
    · by_contra hbad
      apply leaf_14 w hr hw hu hs
      linarith only [hbad]
  · right
    have hp0 : w 4 ≤ (61:ℝ)/1000 := by linarith only [h4]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · by_contra hbad
      apply leaf_2 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_3 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_4 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_5 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_6 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_7 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_8 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_9 w hr hw hu hs hp0
      linarith only [hbad]

end MathFleetLocalProfileCover


namespace MathFleetNatVega
open scoped BigOperators

def profile2 : V → ℕ
  | Sum.inl i => ![0,0,0,10,49,0,10,25] i
  | Sum.inr i => ![61,101,0,183,0,61,0,0] i

theorem profile2_mass : (∑ v : V, profile2 v) = 500 := by decide

theorem profile2_energy : (∑ u : V, ∑ v : V,
    if MathFleetVegaStructure.adj u v then profile2 u*profile2 v else 0) ≤ 40000 := by decide

theorem profile2_isolated : ∀ v : V,
    MathFleetVegaStructure.adj (Sum.inr 3) v → profile2 v = 0 := by decide

theorem profile2_fits (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h3 : 10 ≤ 1000*w (Sum.inl 3))
    (h4 : 49 ≤ 1000*w (Sum.inl 4))
    (h6 : 10 ≤ 1000*w (Sum.inl 6))
    (h7 : 25 ≤ 1000*w (Sum.inl 7))
    (h8 : 61 ≤ 1000*w (Sum.inr 0))
    (h9 : 101 ≤ 1000*w (Sum.inr 1))
    (h11 : 183 ≤ 1000*w (Sum.inr 3))
    (h13 : 61 ≤ 1000*w (Sum.inr 5)) :
    ∀ v, (profile2 v : ℝ) ≤ 1000*w v := by
  intro v
  have hv := hw v
  rcases v with i | i
  · fin_cases i <;> norm_num [profile2] <;> first | assumption | linarith only [hv]
  · fin_cases i <;> norm_num [profile2] <;> first | assumption | linarith only [hv]

def vector (w : V → ℝ) (i : Fin 16) : ℝ :=
  match i.val with
  | 0 => w (Sum.inl 0)
  | 1 => w (Sum.inl 1)
  | 2 => w (Sum.inl 2)
  | 3 => w (Sum.inl 3)
  | 4 => w (Sum.inl 4)
  | 5 => w (Sum.inl 5)
  | 6 => w (Sum.inl 6)
  | 7 => w (Sum.inl 7)
  | 8 => w (Sum.inr 0)
  | 9 => w (Sum.inr 1)
  | 10 => w (Sum.inr 2)
  | 11 => w (Sum.inr 3)
  | 12 => w (Sum.inr 4)
  | 13 => w (Sum.inr 5)
  | 14 => w (Sum.inr 6)
  | _ => w (Sum.inr 7)

theorem summation_univ : (Finset.univ : Finset V) =
    {(Sum.inl 0), (Sum.inl 1), (Sum.inl 2), (Sum.inl 3), (Sum.inl 4), (Sum.inl 5), (Sum.inl 6), (Sum.inl 7), (Sum.inr 0), (Sum.inr 1), (Sum.inr 2), (Sum.inr 3), (Sum.inr 4), (Sum.inr 5), (Sum.inr 6), (Sum.inr 7)} := by decide

theorem mass_vector (w : V → ℝ) :
    (∑ v : V, w v) = w (Sum.inl 0) + w (Sum.inl 1) + w (Sum.inl 2) + w (Sum.inl 3) + w (Sum.inl 4) + w (Sum.inl 5) + w (Sum.inl 6) + w (Sum.inl 7) + w (Sum.inr 0) + w (Sum.inr 1) + w (Sum.inr 2) + w (Sum.inr 3) + w (Sum.inr 4) + w (Sum.inr 5) + w (Sum.inr 6) + w (Sum.inr 7) := by
  norm_num [summation_univ, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

theorem local_region_sparse (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hu : ∀ v, w v ≤ (1:ℝ)/5) (hs : (∑ v : V, w v) = 1)
    (hr : MathFleetLocalProfileCover.Region (vector w)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1:ℝ)/2 ∧
      (1:ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q graph
        (fun v => if v ∈ I then w v else if v=j then
          (1:ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 := by
  have hv0 : ∀ i, 0 ≤ vector w i := by
    intro i
    fin_cases i <;> exact hw _
  have hv1 : ∀ i, vector w i ≤ (1:ℝ)/5 := by
    intro i
    fin_cases i <;> exact hu _
  have hvs : vector w 0 + vector w 1 + vector w 2 + vector w 3 + vector w 4 + vector w 5 + vector w 6 + vector w 7 + vector w 8 + vector w 9 + vector w 10 + vector w 11 + vector w 12 + vector w 13 + vector w 14 + vector w 15 = 1 := by
    change w (Sum.inl 0) + w (Sum.inl 1) + w (Sum.inl 2) + w (Sum.inl 3) + w (Sum.inl 4) + w (Sum.inl 5) + w (Sum.inl 6) + w (Sum.inl 7) + w (Sum.inr 0) + w (Sum.inr 1) + w (Sum.inr 2) + w (Sum.inr 3) + w (Sum.inr 4) + w (Sum.inr 5) + w (Sum.inr 6) + w (Sum.inr 7) = 1
    rw [← mass_vector]
    exact hs
  obtain hc | hc := MathFleetLocalProfileCover.region_covered (vector w) hr hv0 hv1 hvs
  · rcases hc with ⟨h4,h7,h8,h9,h11,h13⟩
    exact profile_sparse w (profile_fits w hw h4 h7 h8 h9 h11 h13)
  · rcases hc with ⟨h3,h4,h6,h7,h8,h9,h11,h13⟩
    exact MathFleetNatProfiles.sparse_mask_of_nat_profile graph w profile2
      profile2_mass profile2_energy (profile2_fits w hw h3 h4 h6 h7 h8 h9 h11 h13)

end MathFleetNatVega
