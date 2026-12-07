import PhysicalResidueLaws
import DyadicTenClassification
import ReflectionTenCanonical
import FiniteForeignPalette
import Mathlib.Data.Fintype.EquivFin

namespace Erdos132.CommonResidueRarity
open Finset Erdos132.PlanarGram Erdos132.PhysicalCensusLaws Erdos132.TenLocalMarkedSupport OMA.S_erdos_132
open scoped Classical

/-- Forget the temporary numbering of an arbitrary ten-point set. -/
theorem forget (T : Finset Plane) (M : Finset ℝ) (X : V→Plane) (E : V→V→Bool)
    (onto : ∀q∈T,∃i,X i=q)
    (marked : ∀i j,E i j=true ↔ i≠j ∧ dist (X i) (X j)∈M)
    (classed : Star E ∨ DyadicTenClassification.Four E) : StarOrFour (ReflectionTenCanonical.graph T M) := by
  classical
  have extract {z : Finset Plane} (he : z∈ReflectionTenCanonical.graph T M) :
      ∃i j,E i j=true ∧ z={X i,X j} := by
    obtain ⟨⟨u,v⟩,mem,eq⟩ := mem_image.mp he
    obtain ⟨off,hM⟩ := mem_filter.mp mem
    obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp off
    obtain ⟨i,ui⟩ := onto u hu
    obtain ⟨j,vj⟩ := onto v hv
    have ij : i≠j := fun same => ne (ui.symm.trans ((congrArg X same).trans vj))
    exact ⟨i,j,(marked i j).mpr ⟨ij,by simpa [ui,vj] using hM⟩,by simpa [ui,vj] using eq.symm⟩
  rcases classed with ⟨c,all⟩|⟨S,small,all⟩
  · refine Or.inl ⟨X c,?_⟩
    intro z hz
    obtain ⟨i,j,yes,rfl⟩ := extract hz
    rcases all i j yes with rfl|rfl <;> simp
  · refine Or.inr ⟨S.image X,card_image_le.trans small,?_⟩
    intro z hz v hv
    obtain ⟨i,j,yes,rfl⟩ := extract hz
    obtain ⟨si,sj⟩ := all i j yes
    rcases mem_insert.mp hv with eq|eq
    · exact mem_image.mpr ⟨i,si,eq.symm⟩
    · exact mem_image.mpr ⟨j,sj,(mem_singleton.mp eq).symm⟩

/-- A uniform positive change of a palette whose normalized coefficients
have residue one, in an arbitrary characteristic-three scalar specialization,
forces linearly many actual rare lengths. -/
theorem compared {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] [CharP S 3]
    (realize : R→+*ℝ) (emb : Function.Injective realize) (reduce : R→+*S) (coefficient : ℝ→R)
    (A : Finset Plane) (f : Plane→Plane) (M : Finset ℝ) (x h : ℝ)
    (size : 10≤A.card) (nx : x≠0) (positive : 0<h) (hh : h≠1) (nonempty : M.Nonempty)
    (realized : ∀d∈M,∃e∈A.offDiag,dist e.1 e.2=d)
    (level : ∀d∈M,d^2=x*realize (coefficient d)) (one : ∀d∈M,reduce (coefficient d)=1)
    (rule : ∀e∈A.offDiag,sqDist (f e.1) (f e.2)=if dist e.1 e.2∈M then h*sqDist e.1 e.2 else sqDist e.1 e.2) :
    A.card≤4*(rareDistances A).card+2 ∧ 2≤(rareDistances A).card := by
  classical
  apply ReflectionTenCanonical.quarter A f M h size positive hh nonempty realized rule
  intro T ta card
  let e : T ≃ V := Fintype.equivFinOfCardEq (by simpa using card)
  let X (i : V) := (e.symm i).val
  let E (i j : V) := decide (i≠j ∧ dist (X i) (X j)∈M)
  let w (i j : V) := coefficient (dist (X i) (X j))
  have inj : Function.Injective X := Subtype.val_injective.comp e.symm.injective
  have mark (i j : V) : E i j=true ↔ i≠j ∧ dist (X i) (X j)∈M := decide_eq_true_iff
  apply forget T M X E (fun q hq => ⟨e ⟨q,hq⟩,by simp [X]⟩) mark
  apply DyadicTenClassification.classify E
  apply PhysicalResidueLaws.of_common_residue realize emb reduce X (fun i => f (X i)) E w inj
    (fun i j => by simp only [E,ne_comm i j,dist_comm (X i) (X j)])
    (fun i => by simp [E]) nx positive hh
  · exact fun i j yes => level _ ((mark i j).mp yes).2
  · exact fun i j yes => one _ ((mark i j).mp yes).2
  · intro i j
    by_cases eq : i=j
    · subst j
      simp [sqDist,E]
    · have off : (X i,X j)∈A.offDiag := mem_offDiag.mpr ⟨ta (e.symm i).property,ta (e.symm j).property,inj.ne eq⟩
      simpa [E,eq] using rule _ off

/-- Absolute coefficients live in K and in one residue-one class. A foreign
positive multiplier then supplies the positive comparison placement itself. -/
theorem foreign {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] [CharP S 3]
    (realize : R→+*ℝ) (emb : Function.Injective realize) (reduce : R→+*S) (coefficient : ℝ→R)
    (A : Finset Plane) (M : Finset ℝ) (K : Subfield ℝ) (x : ℝ)
    (size : 10≤A.card) (positive : 0<x) (outside : x∉K) (nonempty : M.Nonempty)
    (realized : ∀d∈M,∃e∈A.offDiag,dist e.1 e.2=d)
    (level : ∀d∈M,d^2=x*realize (coefficient d)) (one : ∀d∈M,reduce (coefficient d)=1)
    (inK : ∀d∈M,realize (coefficient d)∈K)
    (fixed : ∃e∈A.offDiag,dist e.1 e.2∉M)
    (ordinary : ∀e∈A.offDiag,dist e.1 e.2∉M→sqDist e.1 e.2∈K) :
    A.card≤4*(rareDistances A).card+2 ∧ 2≤(rareDistances A).card := by
  have zero : (0:ℝ)∉M := by
    intro no
    obtain ⟨⟨a,b⟩,edge,d⟩ := realized 0 no
    exact (mem_offDiag.mp edge).2.2 (dist_eq_zero.mp d)
  obtain ⟨d,hd⟩ := nonempty
  obtain ⟨e,he,de⟩ := realized d hd
  have varies : ∃p∈A.offDiag,dist p.1 p.2∈M := ⟨e,he,de.symm ▸ hd⟩
  have special (p : Plane × Plane) (_ : p∈A.offDiag) (yes : dist p.1 p.2∈M) : sqDist p.1 p.2/x∈K := by
    let v := realize (coefficient (dist p.1 p.2))
    have coeff : v∈K := inK _ yes
    have sq : sqDist p.1 p.2=x*v := level _ yes
    rw [sq]
    have cancel : x*v/x=v := by field_simp [positive.ne']
    rwa [cancel]
  obtain ⟨h,hp,hh,g,compare⟩ := FiniteForeignPalette.measured A M K x (by omega) positive outside zero fixed varies ordinary special
  exact compared realize emb reduce coefficient A g M x h size positive.ne' hp hh nonempty realized level one compare

end Erdos132.CommonResidueRarity
#print axioms Erdos132.CommonResidueRarity.forget
#print axioms Erdos132.CommonResidueRarity.compared
#print axioms Erdos132.CommonResidueRarity.foreign
