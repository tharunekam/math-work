import EightEndpointDeletions
import ReplacementRows
import SaturatedEven
import DiameterCount

namespace Erdos132.NineTenReduction
open Finset Erdos132.PlanarGram
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

noncomputable abbrev spectrum (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun e => dist e.1 e.2)

theorem spectrum_mono {A B : Finset Plane} (sub : A ⊆ B) : spectrum A ⊆ spectrum B := by
  intro d hd
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hm
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,rfl⟩

/-- At nine sites it suffices to test the configurations with at most four colours. -/
theorem nine_of_four_colour_cases (A : Finset Plane) (cardA : A.card=9)
    (few : (spectrum A).card ≤ 4 → 2 ≤ (rareDistances A).card) :
    2 ≤ (rareDistances A).card := by
  by_contra! h
  have b := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card < (rareDistances A).card + A.card/2 at b
  exact (Nat.not_le_of_lt h) (few (by omega))

/-- A finite pattern classification suffices for ten sites. Its three
inputs are a lower bound on the ten-site spectrum, a four-colour lower
bound at nine sites, and degree two in each colour of a nine-site pattern
whose colour multiplicities are all at most eleven. -/
theorem ten_of_four_colour_cases (A : Finset Plane) (cardA : A.card = 10)
    (five : 5 ≤ (spectrum A).card)
    (classify : ∀ B : Finset Plane, B.card=9 → (spectrum B).card≤4 →
      (spectrum B).card=4 ∧
        ((∀ d ∈ spectrum B, pairMultiplicity B d ≤ 11) →
          ∀ z ∈ B, ∀ d ∈ spectrum B, (B.filter (fun w => dist z w = d)).card = 2)) :
    2 ≤ (rareDistances A).card := by
  classical
  by_contra! h
  have b := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card < (rareDistances A).card + A.card/2 at b
  have c5 : (spectrum A).card=5 := by omega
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
  obtain ⟨single,freq⟩ := Erdos132.FrequencyBudget.even_saturated_counts A 5 (by decide)
    (by omega) c5 D rareD (by omega)
  let T := (spectrum A).erase D
  have cT : T.card = 4 := by change ((spectrum A).erase D).card=4; rw [card_erase_of_mem hD,c5]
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
    have n9 : (A.erase v).card=9 := by rw [card_erase_of_mem hv,cardA]
    obtain ⟨n4,rows⟩ := classify (A.erase v) n9 ((card_le_card sub).trans cT.le)
    have eq : spectrum (A.erase v)=T := eq_of_subset_of_card_le sub (by omega)
    refine ⟨eq,?_⟩
    have small (d : ℝ) (hd : d∈spectrum (A.erase v)) : pairMultiplicity (A.erase v) d≤11 := by
      have dt : d ∈ T := sub hd
      have c := freq d (mem_erase.mp dt).2 (mem_erase.mp dt).1
      have le := Erdos132.DiameterSeparation.multiplicity_mono (erase_subset v A) d
      omega
    simpa only [eq] using rows small
  obtain ⟨eqO,rowO⟩ := cut o ho (Or.inl rfl)
  obtain ⟨eqU,rowU⟩ := cut u hu (Or.inr rfl)
  let S := (A.erase o).erase u
  have um : u∈A.erase o := mem_erase.mpr ⟨ou.symm,hu⟩
  have om : o∈A.erase u := mem_erase.mpr ⟨ou,ho⟩
  have cs : S.card=8 := by change ((A.erase o).erase u).card=8; rw [card_erase_of_mem um,card_erase_of_mem ho,cardA]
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

end Erdos132.NineTenReduction

#print axioms Erdos132.NineTenReduction.spectrum_mono
#print axioms Erdos132.NineTenReduction.nine_of_four_colour_cases
#print axioms Erdos132.NineTenReduction.ten_of_four_colour_cases
