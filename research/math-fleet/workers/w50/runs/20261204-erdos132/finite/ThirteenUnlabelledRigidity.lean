import ThirteenMetricSimilarity
import ThirteenRegularShapes
import ThirteenOrbitCoverage

namespace Erdos132.ThirteenUnlabelledRigidity

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.ThirteenWordOrbit (representative Covered)
open Erdos132.ExtensionCensus (Plane)
open Erdos132.EqualityPattern (code radius)
open Erdos132.PackedTriangle (Edge)
open Erdos132.CyclicRimGeometry (complex)
open Erdos132.RhombusPolarization (Realizes)
open Erdos132.ThirteenRegularShapes (IsShape)
open Erdos132.ComplexMetricSimilarity (Similar)

def sites (f : Vertex ↪ Plane) : Set ℂ := Set.range (fun a => complex (f a))

/-- The complete unlabelled site sets correspond under one ambient direct
or reflected plane similarity. -/
def SimilarSets (X Y : Set ℂ) : Prop :=
  ∃ (ρ : ℂ →+* ℂ) (c b : ℂ), (ρ=RingHom.id ℂ ∨ ρ=starRingEnd ℂ) ∧
    b ≠ 0 ∧ X = (fun z => c+b*ρ z) '' Y

private theorem of_labelled {f g : Vertex ↪ Plane}
    (h : Similar (fun i => complex (f i)) (fun i => complex (g i))) :
    SimilarSets (sites f) (sites g) := by
  obtain ⟨ρ,c,b,orientation,ne,eq⟩ := h
  refine ⟨ρ,c,b,orientation,ne,?_⟩
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨complex (g i),⟨i,rfl⟩,(eq i).symm⟩
  · rintro ⟨z,⟨i,rfl⟩,rfl⟩
    exact ⟨i,eq i⟩

private theorem common_shape {f g : Vertex ↪ Plane} {S : Set ℂ}
    (hf : IsShape f S) (hg : IsShape g S) : SimilarSets (sites f) (sites g) := by
  obtain ⟨A,U,un,F⟩ := hf
  obtain ⟨B,V,vn,G⟩ := hg
  change sites f = _ at F
  change sites g = _ at G
  refine ⟨RingHom.id ℂ,A-(U/V)*B,U/V,Or.inl rfl,div_ne_zero un vn,?_⟩
  rw [F,G]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨B+V*x,⟨x,hx,rfl⟩,?_⟩
    change A-(U/V)*B+(U/V)*(B+V*x) = A+U*x
    field_simp [vn] <;> ring
  · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨x,hx,?_⟩
    change A+U*x = A-(U/V)*B+(U/V)*(B+V*x)
    field_simp [vn] <;> ring

private theorem realize {w : ℕ} (f : Vertex ↪ Plane)
    (pattern : ∀ e h : Edge, code w e=code w h ↔ radius f e=radius f h) :
    ∃ v : ℕ → ℝ, Realizes w f v := by
  obtain ⟨length,measured⟩ := Erdos132.EqualityPattern.palette_of_pattern w f pattern
  obtain ⟨v,real,_⟩ := Erdos132.RhombusPolarization.from_palette f length
    (fun i j ij => measured ⟨(i,j),ij⟩)
  exact ⟨v,real⟩

/-- Every named class has at most one unlabelled similarity type. -/
theorem named (i : Fin 325) (f g : Vertex ↪ Plane)
    (pf : ∀ e h : Edge, code (representative i) e=code (representative i) h ↔ radius f e=radius f h)
    (pg : ∀ e h : Edge, code (representative i) e=code (representative i) h ↔ radius g e=radius g h) :
    SimilarSets (sites f) (sites g) := by
  obtain ⟨v,rf⟩ := realize f pf
  obtain ⟨x,rg⟩ := realize g pg
  by_cases h151 : i=151
  · subst i
    rw [Erdos132.ThirteenWordOrbit.lookup151] at rf rg
    exact common_shape (Erdos132.ThirteenRegularShapes.dodecagon f v rf)
      (Erdos132.ThirteenRegularShapes.dodecagon g x rg)
  by_cases h213 : i=213
  · subst i
    rw [Erdos132.ThirteenWordOrbit.lookup213] at rf rg
    exact common_shape (Erdos132.ThirteenRegularShapes.punctured_thirteen f v rf)
      (Erdos132.ThirteenRegularShapes.punctured_thirteen g x rg)
  by_cases h214 : i=214
  · subst i
    rw [Erdos132.ThirteenWordOrbit.lookup214] at rf rg
    exact common_shape (Erdos132.ThirteenRegularShapes.tridecagon f v rf)
      (Erdos132.ThirteenRegularShapes.tridecagon g x rg)
  exact of_labelled (Erdos132.ThirteenMetricSimilarity.triangular i h151 h213 h214 f g pf pg)

private theorem reindexed_sites (σ : Equiv.Perm Vertex) (f : Vertex ↪ Plane) :
    sites (σ.toEmbedding.trans f)=sites f := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨σ.symm i,congrArg (fun j => complex (f j)) (σ.apply_symm_apply i)⟩

/-- Any two configurations realizing the same one of the 10,099 original
indexed equality patterns are similar as unlabelled planar sets. -/
theorem all_10099 {w : ℕ} (mem : ∃ b ∈ Erdos132.WordFrequency.census, ∃ p ∈ b, w ∈ p)
    (f g : Vertex ↪ Plane)
    (pf : ∀ e h : Edge, code w e=code w h ↔ radius f e=radius f h)
    (pg : ∀ e h : Edge, code w e=code w h ↔ radius g e=radius g h) :
    SimilarSets (sites f) (sites g) := by
  obtain ⟨i,c,h⟩ := Erdos132.ThirteenWordOrbit.complete mem
  let σ := Erdos132.ThirteenWordOrbit.permutation h
  have matchWord := Erdos132.ThirteenWordOrbit.matches h
  have result := named i (σ.toEmbedding.trans f) (σ.toEmbedding.trans g)
    (Erdos132.ReindexedPattern.reindexed σ matchWord f pf)
    (Erdos132.ReindexedPattern.reindexed σ matchWord g pg)
  simpa only [reindexed_sites] using result

end Erdos132.ThirteenUnlabelledRigidity
#print axioms Erdos132.ThirteenUnlabelledRigidity.named
#print axioms Erdos132.ThirteenUnlabelledRigidity.all_10099
