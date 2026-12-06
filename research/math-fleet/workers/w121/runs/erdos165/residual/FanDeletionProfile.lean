import Mathlib

namespace Erdos165.FanDeletionProfile

variable {ι : Type*} [DecidableEq ι]

/-- Exact zero-one vertex-set model of a fan after a puncture.
The three finsets in the last arguments are selected slots of each type.
The three deletion finsets are in the same order; a,b delete endpoints. -/
def Admissible (arc : ι → ι → Prop) (S D E F : Finset ι)
    (a b u v : ℕ) (T X Y : Finset ι) : Prop :=
  u + v ≤ 1 ∧ u + a ≤ 1 ∧ v + b ≤ 1 ∧
  T ⊆ S ∧ X ⊆ S ∧ Y ⊆ S ∧
  Disjoint T D ∧ Disjoint X E ∧ Disjoint Y F ∧
  Disjoint T X ∧ Disjoint T Y ∧
  (0 < u → X = ∅) ∧ (0 < v → Y = ∅) ∧
  (∀ i ∈ X, ∀ j ∈ Y, ¬ arc i j)

/-- The two endpoint-and-induced-matching families force a deletion
budget of at least 3g-1, even without semicompleteness. -/
theorem puncture_floor (D E F : Finset ι) (a b g : ℕ)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hu : g ≤ a + (D ∩ F).card)
    (hv : g ≤ b + (D ∩ E).card) :
    3 * g ≤ a + b + D.card + E.card + F.card + 1 := by
  have hDE : D ∩ E ⊆ D := Finset.inter_subset_left
  have hDF : D ∩ F ⊆ D := Finset.inter_subset_left
  have hED : D ∩ E ⊆ E := Finset.inter_subset_right
  have hFD : D ∩ F ⊆ F := Finset.inter_subset_right
  have h1 := Finset.card_le_card hDE
  have h2 := Finset.card_le_card hDF
  have h3 := Finset.card_le_card hED
  have h4 := Finset.card_le_card hFD
  omega

/-- Equality in the weaker budget forces both endpoints and the
same collection of entire slots to be removed. -/
theorem puncture_near_equality (D E F : Finset ι) (a b g : ℕ)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hu : g ≤ a + (D ∩ F).card)
    (hv : g ≤ b + (D ∩ E).card)
    (hcost : a + b + D.card + E.card + F.card < 3 * g) :
    a = 1 ∧ b = 1 ∧ D = E ∧ D = F ∧ D.card + 1 = g := by
  have hDE : D ∩ E ⊆ D := Finset.inter_subset_left
  have hDF : D ∩ F ⊆ D := Finset.inter_subset_left
  have hED : D ∩ E ⊆ E := Finset.inter_subset_right
  have hFD : D ∩ F ⊆ F := Finset.inter_subset_right
  have h1 := Finset.card_le_card hDE
  have h2 := Finset.card_le_card hDF
  have h3 := Finset.card_le_card hED
  have h4 := Finset.card_le_card hFD
  have heD : D ∩ E = D := Finset.eq_of_subset_of_card_le hDE (by omega)
  have heE : D ∩ E = E := Finset.eq_of_subset_of_card_le hED (by omega)
  have hfD : D ∩ F = D := Finset.eq_of_subset_of_card_le hDF (by omega)
  have hfF : D ∩ F = F := Finset.eq_of_subset_of_card_le hFD (by omega)
  exact ⟨by omega, by omega, heD.symm.trans heE, hfD.symm.trans hfF, by omega⟩

/-- Select u when present, and one surviving vertex of every t-y edge.
This is a graph-level lower witness in the exact finite model. -/
theorem endpoint_matching_loss (arc : ι → ι → Prop)
    (S D E F : Finset ι) (a b g : ℕ)
    (hD : D ⊆ S) (ha : a ≤ 1) (hb : b ≤ 1)
    (hcap : ∀ u v T X Y, Admissible arc S D E F a b u v T X Y →
      u + v + T.card + X.card + Y.card + g ≤ S.card + 1) :
    g ≤ a + (D ∩ F).card := by
  classical
  let T := S \ D
  let Y := D \ F
  have hT : T ⊆ S := Finset.sdiff_subset
  have hY : Y ⊆ S := by
    intro i hi
    exact hD (Finset.mem_sdiff.mp hi).1
  have hTd : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro i hi hd
    exact (Finset.mem_sdiff.mp hi).2 hd
  have hYd : Disjoint Y F := by
    rw [Finset.disjoint_left]
    intro i hi hd
    exact (Finset.mem_sdiff.mp hi).2 hd
  have hTY : Disjoint T Y := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hallowed : Admissible arc S D E F a b (1-a) 0 T ∅ Y := by
    exact ⟨by omega, by omega, by omega, hT, by simp, hY,
      hTd, by simp, hYd, by simp, hTY, by simp, by simp, by simp⟩
  have hc := hcap _ _ _ _ _ hallowed
  simp only [Finset.card_empty, Nat.add_zero] at hc
  have htcard : T.card + D.card = S.card :=
    Finset.card_sdiff_add_card_eq_card hD
  have hdiff : D \ F = D \ (D ∩ F) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hycard : Y.card + (D ∩ F).card = D.card := by
    dsimp [Y]
    rw [hdiff]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  omega

/-- Both endpoint matching losses, using symmetry of the vertex model. -/
theorem matching_losses (arc : ι → ι → Prop)
    (S D E F : Finset ι) (a b g : ℕ)
    (hD : D ⊆ S) (ha : a ≤ 1) (hb : b ≤ 1)
    (hcap : ∀ u v T X Y, Admissible arc S D E F a b u v T X Y →
      u + v + T.card + X.card + Y.card + g ≤ S.card + 1) :
    g ≤ a + (D ∩ F).card ∧ g ≤ b + (D ∩ E).card := by
  have hfirst := endpoint_matching_loss arc S D E F a b g hD ha hb hcap
  have hcap' : ∀ u v T X Y, Admissible (fun i j => arc j i) S D F E b a u v T X Y →
      u + v + T.card + X.card + Y.card + g ≤ S.card + 1 := by
    intro u v T X Y h
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
    have horig : Admissible arc S D E F a b v u T Y X :=
      ⟨by omega, h3, h2, h4, h6, h5, h7, h9, h8, h11, h10,
        h13, h12, fun i hi j hj => h14 j hj i hi⟩
    have hc := hcap _ _ _ _ _ horig
    omega
  exact ⟨hfirst, endpoint_matching_loss (fun i j => arc j i)
    S D F E b a g hD hb ha hcap'⟩

/-- Full lower half of the exact deletion profile, in the explicit
vertex-set model. Semicompleteness is not needed for this implication:
only the matching families and an intact double slot are used. -/
theorem fan_puncture_lower (arc : ι → ι → Prop)
    (S D E F : Finset ι) (a b g : ℕ)
    (hD : D ⊆ S) (ha : a ≤ 1) (hb : b ≤ 1)
    (hg : g ≤ S.card) (hloop : ∀ i, ¬ arc i i)
    (hcap : ∀ u v T X Y, Admissible arc S D E F a b u v T X Y →
      u + v + T.card + X.card + Y.card + g ≤ S.card + 1) :
    3 * g ≤ a + b + D.card + E.card + F.card := by
  classical
  by_contra! hbad
  obtain ⟨hu,hv⟩ := matching_losses arc S D E F a b g hD ha hb hcap
  obtain ⟨ha1,hb1,hDE,hDF,hcard⟩ :=
    puncture_near_equality D E F a b g ha hb hu hv hbad
  subst E
  subst F
  have hrest := Finset.card_sdiff_add_card_eq_card hD
  have hpos : 0 < (S \ D).card := by omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  let T := (S \ D).erase i
  have hTsub : T ⊆ S := by
    intro j hj
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).1
  have hTdis : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro j hj hd
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2 hd
  have hsingleS : ({i} : Finset ι) ⊆ S := by
    intro j hj
    have hji := Finset.mem_singleton.mp hj
    subst j
    exact (Finset.mem_sdiff.mp hi).1
  have hsingleD : Disjoint ({i} : Finset ι) D := by
    rw [Finset.disjoint_left]
    intro j hj hd
    have hji := Finset.mem_singleton.mp hj
    subst j
    exact (Finset.mem_sdiff.mp hi).2 hd
  have hdis : Disjoint T ({i} : Finset ι) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    have hji := Finset.mem_singleton.mp hj'
    subst j
    exact (Finset.mem_erase.mp hj).1 rfl
  have hallowed : Admissible arc S D D D a b 0 0 T {i} {i} := by
    refine ⟨by omega, by omega, by omega, hTsub, hsingleS, hsingleS,
      hTdis, hsingleD, hsingleD, hdis, hdis, by simp, by simp, ?_⟩
    intro j hj k hk
    have hji := Finset.mem_singleton.mp hj
    have hki := Finset.mem_singleton.mp hk
    subst j
    subst k
    exact hloop i
  have hc := hcap _ _ _ _ _ hallowed
  simp only [Finset.card_singleton, Nat.zero_add] at hc
  have htcard : T.card = (S \ D).card - 1 := Finset.card_erase_of_mem hi
  omega

/-- Removing all three vertices in each of P slots achieves the cap.
This gives the upper half of the deletion profile. -/
theorem whole_slot_upper (arc : ι → ι → Prop)
    (S P T X Y : Finset ι) (u v : ℕ)
    (hP : P ⊆ S)
    (hsemi : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → arc i j ∨ arc j i)
    (h : Admissible arc S P P P 0 0 u v T X Y) :
    u + v + T.card + X.card + Y.card + P.card ≤ S.card + 1 := by
  classical
  rcases h with ⟨h1,h2,h3,hT,hX,hY,hTP,hXP,hYP,hTX,hTY,hux,hvy,hcross⟩
  have hdouble : (X ∩ Y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hne
    have hi' := Finset.mem_inter.mp hi
    have hj' := Finset.mem_inter.mp hj
    rcases hsemi i (hX hi'.1) j (hX hj'.1) hne with h | h
    · exact hcross i hi'.1 j hj'.2 h
    · exact hcross j hj'.1 i hi'.2 h
  have hbudget : u + v + (X ∩ Y).card ≤ 1 := by
    by_cases hzero : u + v = 0
    · omega
    · have hpos : 0 < u ∨ 0 < v := by omega
      rcases hpos with hu | hv
      · rw [hux hu]
        simp
        omega
      · rw [hvy hv]
        simp
        omega
  have hdis : Disjoint T (X ∪ Y) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rcases Finset.mem_union.mp hj with hx | hy
    · exact Finset.disjoint_left.mp hTX hi hx
    · exact Finset.disjoint_left.mp hTY hi hy
  have hsub : T ∪ (X ∪ Y) ⊆ S \ P := by
    intro i hi
    apply Finset.mem_sdiff.mpr
    rcases Finset.mem_union.mp hi with ht | hx
    · exact ⟨hT ht, fun hp => Finset.disjoint_left.mp hTP ht hp⟩
    · rcases Finset.mem_union.mp hx with hx | hy
      · exact ⟨hX hx, fun hp => Finset.disjoint_left.mp hXP hx hp⟩
      · exact ⟨hY hy, fun hp => Finset.disjoint_left.mp hYP hy hp⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hc
  have hxy := Finset.card_union_add_card_inter X Y
  have hrest := Finset.card_sdiff_add_card_eq_card hP
  omega

/-- If an optimal puncture avoids both endpoints, it consists of whole slots. -/
theorem endpoint_avoiding_optimum (D E F : Finset ι) (g : ℕ)
    (hu : g ≤ (D ∩ F).card) (hv : g ≤ (D ∩ E).card)
    (hcost : D.card + E.card + F.card ≤ 3 * g) :
    D = E ∧ D = F ∧ D.card = g := by
  have hDE : D ∩ E ⊆ D := Finset.inter_subset_left
  have hDF : D ∩ F ⊆ D := Finset.inter_subset_left
  have hED : D ∩ E ⊆ E := Finset.inter_subset_right
  have hFD : D ∩ F ⊆ F := Finset.inter_subset_right
  have h1 := Finset.card_le_card hDE
  have h2 := Finset.card_le_card hDF
  have h3 := Finset.card_le_card hED
  have h4 := Finset.card_le_card hFD
  have heD : D ∩ E = D := Finset.eq_of_subset_of_card_le hDE (by omega)
  have heE : D ∩ E = E := Finset.eq_of_subset_of_card_le hED (by omega)
  have hfD : D ∩ F = D := Finset.eq_of_subset_of_card_le hDF (by omega)
  have hfF : D ∩ F = F := Finset.eq_of_subset_of_card_le hFD (by omega)
  exact ⟨heD.symm.trans heE, hfD.symm.trans hfF, by omega⟩

end Erdos165.FanDeletionProfile

#print axioms Erdos165.FanDeletionProfile.puncture_floor
#print axioms Erdos165.FanDeletionProfile.puncture_near_equality
#print axioms Erdos165.FanDeletionProfile.endpoint_matching_loss
#print axioms Erdos165.FanDeletionProfile.matching_losses
#print axioms Erdos165.FanDeletionProfile.fan_puncture_lower
#print axioms Erdos165.FanDeletionProfile.whole_slot_upper
#print axioms Erdos165.FanDeletionProfile.endpoint_avoiding_optimum
