import NineTenReduction
import SecondDistanceCore

namespace Erdos132.EvenDeletionTransfer

open Finset Erdos132.PlanarGram Erdos132.NineTenReduction
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- A length occurring on more than |A| unordered pairs survives every single-site deletion. -/
theorem survives_heavy (A : Finset Plane) (v : Plane) (t : ℝ)
    (heavy : A.card < pairMultiplicity A t) : t ∈ spectrum (A.erase v) := by
  classical
  let R := fun x y : Plane => dist x y = t
  have symm (x y : Plane) (h : R x y) : R y x := (dist_comm y x).trans h
  by_contra missing
  have none : Erdos132.SecondDistanceCore.arcs R (A.erase v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact missing (mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have bound := Erdos132.SecondDistanceCore.erase_arcs_le R symm A v
  rw [none,card_empty,Nat.zero_add] at bound
  have deg : (Erdos132.SecondDistanceCore.neighbors R A v).card ≤ A.card := card_filter_le _ _
  change A.card < (Erdos132.SecondDistanceCore.arcs R A).card/2 at heavy
  omega

abbrev DiameterEnd (A : Finset Plane) (v : Plane) : Prop :=
  ∃ u ∈ A, v ≠ u ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dist v u

/-- The odd sets needing classification come from deleting a diameter endpoint.
Their precise spectrum size follows from the multiplicity budget on the even parent. -/
theorem even_of_balanced_deletions (A : Finset Plane) (m : ℕ) (atLeast : 3 ≤ m)
    (size : A.card = 2*m) (many : m ≤ (spectrum A).card)
    (classify : ∀ v ∈ A, DiameterEnd A v → (spectrum (A.erase v)).card = m-1 →
      (∀ t ∈ spectrum (A.erase v), pairMultiplicity (A.erase v) t ≤ 2*m+1) →
      ∀ z ∈ A.erase v, ∀ t ∈ spectrum (A.erase v),
        ((A.erase v).filter (fun w => dist z w = t)).card = 2) :
    2 ≤ (rareDistances A).card := by
  classical
  by_contra! h
  have b := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card < (rareDistances A).card + A.card/2 at b
  have exactSize : (spectrum A).card=m := by omega
  have nonempty : (spectrum A).Nonempty := card_pos.mp (by omega)
  let D := (spectrum A).max' nonempty
  have hD : D ∈ spectrum A := max'_mem _ _
  obtain ⟨⟨o,u⟩,hou,edge⟩ := mem_image.mp hD
  obtain ⟨ho,hu,ou⟩ := mem_offDiag.mp hou
  have posD : 0 < D := edge ▸ dist_pos.mpr ou
  have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : dist x y ≤ D := by
    by_cases hxy : x=y
    · simpa only [hxy,dist_self] using posD.le
    · exact le_max' (spectrum A) (dist x y) (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩)
  have rareD : D∈rareDistances A := mem_filter.mpr
    ⟨hD,Erdos132.CollinearRare.realized_pos hD,
     Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A D posD upper)⟩
  obtain ⟨single,freq⟩ := Erdos132.FrequencyBudget.even_saturated_counts A m (by omega)
    size exactSize D rareD (by omega)
  let T := (spectrum A).erase D
  have cT : T.card = m-1 := by change ((spectrum A).erase D).card=m-1; rw [card_erase_of_mem hD,exactSize]
  have cut (v : Plane) (hv : v∈A) (endpt : v=o ∨ v=u) :
      spectrum (A.erase v)=T ∧
      ∀ z ∈ A.erase v, ∀ d ∈ T, ((A.erase v).filter (fun w => dist z w=d)).card=2 := by
    have sub : spectrum (A.erase v) ⊆ T := by
      intro d hd
      apply mem_erase.mpr
      refine ⟨?_,spectrum_mono (erase_subset v A) hd⟩
      rintro rfl
      obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp hd
      obtain ⟨hx,hy,xy⟩ := mem_offDiag.mp hm
      obtain ⟨xv,xA⟩ := mem_erase.mp hx
      obtain ⟨yv,yA⟩ := mem_erase.mp hy
      have unic := Erdos132.DiameterSeparation.unique_pair A single o u ho hu ou edge
        x y xA yA xy he
      rcases unic with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases endpt with rfl|rfl <;> contradiction
    have eq : spectrum (A.erase v)=T := by
      apply Subset.antisymm sub
      intro t ht
      apply survives_heavy A v t
      rw [freq t (mem_erase.mp ht).2 (mem_erase.mp ht).1]
      omega
    refine ⟨eq,?_⟩
    have small (d : ℝ) (hd : d∈spectrum (A.erase v)) : pairMultiplicity (A.erase v) d ≤ 2*m+1 := by
      have dt : d ∈ T := sub hd
      have c := freq d (mem_erase.mp dt).2 (mem_erase.mp dt).1
      have le := Erdos132.DiameterSeparation.multiplicity_mono (erase_subset v A) d
      omega
    have at_diameter : DiameterEnd A v := by
      rcases endpt with vo | vu
      · rw [vo]
        refine ⟨u,hu,ou,?_⟩
        rw [show dist o u=D from edge]
        exact upper
      · rw [vu]
        refine ⟨o,ho,ou.symm,?_⟩
        rw [dist_comm u o,show dist o u=D from edge]
        exact upper
    have rows := classify v hv at_diameter (by rw [eq,cT]) small
    simpa only [eq] using rows
  obtain ⟨eqO,rowO⟩ := cut o ho (Or.inl rfl)
  obtain ⟨eqU,rowU⟩ := cut u hu (Or.inr rfl)
  let S := (A.erase o).erase u
  have um : u∈A.erase o := mem_erase.mpr ⟨ou.symm,hu⟩
  have om : o∈A.erase u := mem_erase.mpr ⟨ou,ho⟩
  have cs : S.card=2*m-2 := by
    change ((A.erase o).erase u).card=2*m-2
    rw [card_erase_of_mem um,card_erase_of_mem ho,size]
    omega
  have iU : insert u S = A.erase o := insert_erase um
  have iO : insert o S = A.erase u := by
    change insert o ((A.erase o).erase u)=A.erase u
    rw [erase_right_comm,insert_erase om]
  have oS : o∉S := fun hs => (mem_erase.mp (mem_of_mem_erase hs)).1 rfl
  have subO : S⊆A.erase o := erase_subset u _
  have subU : S⊆A.erase u := fun z hz => mem_erase.mpr
    ⟨(mem_erase.mp hz).1,mem_of_mem_erase (mem_of_mem_erase hz)⟩
  have line := Erdos132.ReplacementRows.collinear_of_matching_rows S oS ou (by
    intro z hz
    have zo : z≠o := (mem_erase.mp (subO hz)).1
    have dt : dist z o ∈ T := by
      rw [← eqU]
      exact mem_image.mpr ⟨(z,o),mem_offDiag.mpr ⟨subU hz,om,zo⟩,rfl⟩
    rw [iO,iU,rowU z (subU hz) _ dt,rowO z (subO hz) _ dt])
  have lower := Erdos132.CollinearRare.pred_card_le_rare S line
  rw [Erdos132.CollinearRare.rare_eq_realized S line] at lower
  change S.card - 1 ≤ (spectrum S).card at lower
  have le := card_le_card (spectrum_mono subO)
  rw [eqO,cT] at le
  omega

/-- Any counterexample in the saturated even regime has a diameter endpoint
whose deletion leaves a vertex with an unbalanced distance row. -/
theorem unbalanced_endpoint (A : Finset Plane) (m : ℕ) (atLeast : 3 ≤ m)
    (size : A.card = 2*m) (many : m ≤ (spectrum A).card) (few : (rareDistances A).card ≤ 1) :
    ∃ v ∈ A, DiameterEnd A v ∧ (spectrum (A.erase v)).card = m-1 ∧
      (∀ t ∈ spectrum (A.erase v), pairMultiplicity (A.erase v) t ≤ 2*m+1) ∧
      ∃ z ∈ A.erase v, ∃ t ∈ spectrum (A.erase v),
        ((A.erase v).filter (fun w => dist z w = t)).card ≠ 2 := by
  classical
  by_contra missing
  have enough := even_of_balanced_deletions A m atLeast size many (by
    intro v hv endpt count cap z hz t ht
    by_contra wrong
    exact missing ⟨v,hv,endpt,count,cap,z,hz,t,ht,wrong⟩)
  omega

end Erdos132.EvenDeletionTransfer

#print axioms Erdos132.EvenDeletionTransfer.survives_heavy
#print axioms Erdos132.EvenDeletionTransfer.even_of_balanced_deletions
#print axioms Erdos132.EvenDeletionTransfer.unbalanced_endpoint
