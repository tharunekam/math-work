import RotatingFamilyLabels
import CollinearRare

namespace Erdos132.RotationFrequencies

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def chart : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

noncomputable def placed (L : Finset Label) (u : ℂ) : Finset Plane :=
  L.image (fun x => chart (point u x))

private theorem placed_dist (u : ℂ) (x y : Label) :
    dist (chart (point u x)) (chart (point u y))=‖point u x-point u y‖ := by
  rw [chart.dist_map,dist_eq_norm]

private theorem rare_of_unique (S : Finset Plane) {d : ℝ}
    (hit : d∈S.offDiag.image (fun p => dist p.1 p.2))
    (single : ∀ x∈S,∀ y∈S,∀ z∈S,dist x y=d → dist x z=d → y=z) : d∈rareDistances S := by
  let F := S.offDiag.filter (fun p => dist p.1 p.2=d)
  have degree : F.card≤S.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_offDiag.mp (mem_filter.mp hp).1).1
    · rintro ⟨x,y⟩ hxy ⟨a,z⟩ haz first
      change x=a at first
      subst a
      obtain ⟨e,ey⟩ := mem_filter.mp hxy
      obtain ⟨f,fz⟩ := mem_filter.mp haz
      obtain ⟨xs,ys,_⟩ := mem_offDiag.mp e
      exact Prod.ext rfl (single x xs y ys z (mem_offDiag.mp f).2.1 ey fz)
  exact mem_filter.mpr ⟨hit,CollinearRare.realized_pos hit,(Nat.div_le_self F.card 2).trans degree⟩

theorem square_values_rare {L : Finset Label} (nonzero : ∀ x∈L,x.2≠0) {u : ℂ}
    (unit : ‖u‖=1) (good : GoodFamily L u) :
    (rows L).image (rowValue u) ⊆ (rareDistances (placed L u)).image (fun r => r^2) := by
  intro value inside
  obtain ⟨row,hr,rfl⟩ := mem_image.mp inside
  obtain ⟨⟨x,y⟩,edge,rfl⟩ := mem_image.mp hr
  obtain ⟨pair,neq⟩ := mem_filter.mp edge
  obtain ⟨hx,hy⟩ := mem_product.mp pair
  let d := dist (chart (point u x)) (chart (point u y))
  have square : d^2=rowValue u (edgeRow x.1 y.1 x.2 y.2) := by
    rw [show d=‖point u x-point u y‖ from placed_dist u x y]
    exact edge_sq neq x.2 y.2 unit
  have moving : d^2∈(rows L).image (rowValue u) := by
    rw [square]
    exact mem_image_of_mem _ (edge_mem hx hy neq)
  have sep : chart (point u x)≠chart (point u y) := by
    intro same
    have zd : d=0 := by unfold d; rw [same,dist_self]
    have zero : (0:ℝ)∈(rows L).image (rowValue u) := by simpa [zd] using moving
    exact disjoint_left.mp good.apart zero (mem_insert_self _ _)
  have hit : d∈(placed L u).offDiag.image (fun p => dist p.1 p.2) := by
    refine mem_image.mpr ⟨(chart (point u x),chart (point u y)),mem_offDiag.mpr ⟨?_,?_,sep⟩,rfl⟩
    · exact mem_image_of_mem _ hx
    · exact mem_image_of_mem _ hy
  have single : ∀ a∈placed L u,∀ b∈placed L u,∀ c∈placed L u,
      dist a b=d → dist a c=d → b=c := by
    intro a ha b hb c hc ab ac
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    rw [placed_dist] at ab ac
    exact congrArg (fun v => chart (point u v)) (unique_neighbor nonzero unit good moving hp hq ht ab ac)
  exact mem_image.mpr ⟨d,rare_of_unique _ hit single,square⟩

theorem label_rare (L : Finset Label) (nonzero : ∀ x∈L,x.2≠0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → (rows L).card≤(rareDistances (placed L u)).card := by
  obtain ⟨E,reg⟩ := good_family L nonzero
  refine ⟨E,?_⟩
  intro u unit outside
  have good := reg u unit outside
  calc
    _ = ((rows L).image (rowValue u)).card := (card_image_of_injOn good.injective).symm
    _ ≤ ((rareDistances (placed L u)).image (fun r => r^2)).card :=
      card_le_card (square_values_rare nonzero unit good)
    _ ≤ _ := card_image_le

/-- Use each template at the angular speed specified by its index. -/
noncomputable def labels (I : Finset ℕ) (A : ℕ → Finset ℂ) : Finset Label :=
  I.biUnion (fun i => (A i).image (fun a => (i,a)))

/-- Every selected unordered pair of templates contributes its full
signature count as distinct rare distances of the actual Euclidean union. -/
theorem family_rare (I : Finset ℕ) (A : ℕ → Finset ℂ) (J : Finset (ℕ × ℕ))
    (ordered : ∀ p∈J,p.1∈I ∧ p.2∈I ∧ p.1<p.2) (nonzero : ∀ i∈I,∀ a∈A i,a≠0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E →
      (∑ p ∈ J,(Erdos132.GenericRotationSpectrum.signatures (A p.1) (A p.2)).card) ≤
        (rareDistances (placed (labels I A) u)).card := by
  have nz (x : Label) (hx : x∈labels I A) : x.2≠0 := by
    obtain ⟨i,hi,pt⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp pt
    exact nonzero i hi a ha
  obtain ⟨E,regular⟩ := label_rare (labels I A) nz
  have sub : J.biUnion (tagged A) ⊆ rows (labels I A) := by
    intro row hr
    obtain ⟨p,hp,tag⟩ := mem_biUnion.mp hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp tag
    obtain ⟨⟨a,b⟩,edge,rfl⟩ := mem_image.mp hs
    obtain ⟨ha,hb⟩ := mem_product.mp edge
    obtain ⟨iI,jI,lt⟩ := ordered p hp
    have ax : (p.1,a)∈labels I A := mem_biUnion.mpr ⟨p.1,iI,mem_image_of_mem _ ha⟩
    have by_ : (p.2,b)∈labels I A := mem_biUnion.mpr ⟨p.2,jI,mem_image_of_mem _ hb⟩
    simpa only [edgeRow,if_pos lt] using edge_mem ax by_ lt.ne
  refine ⟨E,?_⟩
  intro u unit out
  rw [← count_tags J A (fun p hp => (ordered p hp).2.2)]
  exact (card_le_card sub).trans (regular u unit out)

end Erdos132.RotationFrequencies

#print axioms Erdos132.RotationFrequencies.square_values_rare
#print axioms Erdos132.RotationFrequencies.label_rare
#print axioms Erdos132.RotationFrequencies.family_rare
