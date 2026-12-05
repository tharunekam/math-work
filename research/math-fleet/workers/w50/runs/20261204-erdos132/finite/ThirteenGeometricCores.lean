import ThirteenSecondColour
import ThirteenMaskPlacement

namespace Erdos132.ThirteenGeometricCores

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.ThirteenMatchings
open Erdos132.MatchingNormalization

/-- A universal normalized matching check implies the following intrinsic
alternative for actual Euclidean configurations. No labeling is a hypothesis. -/
theorem geometric_cores (complete : ∀ e ∈ edges, checkSecond e=true)
    {A : Finset Plane} (size : A.card=13) (wide : 7≤(spectrum A).card)
    (few : (rareDistances A).card≤2) :
    (∃ B ⊆ A, B.card=10 ∧ (spectrum B).card≤6) ∨
    ∃ B ⊆ A, B.card=9 ∧ (spectrum B).card≤6 ∧
      ∃ u ∈ rareDistances A, ∃ t ∈ rareDistances A, u≠t ∧ rareDistances A={u,t} ∧
        pairMultiplicity A u=4 ∧ pairMultiplicity A t=4 ∧
        Erdos132.OddScarceCore.MatchingOn A u ∧ Erdos132.OddScarceCore.MatchingOn A t ∧
        u ∉ spectrum B ∧
        (pairMultiplicity B t=1 ∨ pairMultiplicity B t=2) := by
  classical
  rcases Erdos132.OddScarceCore.thirteen_dichotomy size wide few with h | h
  · exact Or.inl h
  right
  obtain ⟨u,t,diff,classes,mu,mt,hu,ht⟩ := h
  obtain ⟨f,full,first⟩ := normalize size hu mu
  obtain ⟨S⟩ := number_second full diff first ht mt
  have rareU : u ∈ rareDistances A := by rw [classes]; simp
  have rareT : t ∈ rareDistances A := by rw [classes]; simp
  have realized : u ∈ spectrum (univ.map f) := by rw [full]; exact (mem_filter.mp rareU).1
  have count := (Erdos132.FrequencyBudget.odd_rare_mass A 6 (by decide) size wide few).1
  have levels : (spectrum (univ.map f)).card≤7 := by rw [full]; exact count.le
  have second (i j : Vertex) (ne : i≠j) : dist (f i) (f j)=t ↔
      edgeCode (i,j) ∈ ({S.code 0,S.code 1,S.code 2,S.code 3} : Finset ℕ) := by
    rw [S.realizes i j ne]
    constructor
    · rintro ⟨k,eq⟩
      rw [eq]
      fin_cases k <;> simp
    · simp only [mem_insert,mem_singleton]
      rintro (h|h|h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
  obtain ⟨B,inside,nine,sp,absent,mult⟩ :=
    Erdos132.ThirteenMaskPlacement.normalized_nine_core levels realized first second
      (complete _ (S.allowed 0)) (S.allowed 0) (S.allowed 1) (S.allowed 2) (S.allowed 3)
      (S.code.strictMono (by decide : (0:Fin 4)<1))
      (S.code.strictMono (by decide : (1:Fin 4)<2))
      (S.code.strictMono (by decide : (2:Fin 4)<3))
      (S.apart 0 1 (by decide)) (S.apart 0 2 (by decide)) (S.apart 0 3 (by decide))
      (S.apart 1 2 (by decide)) (S.apart 1 3 (by decide)) (S.apart 2 3 (by decide))
  exact ⟨B,full ▸ inside,nine,sp,u,rareU,t,rareT,diff,classes,mu,mt,hu,ht,absent,mult⟩

end Erdos132.ThirteenGeometricCores
#print axioms Erdos132.ThirteenGeometricCores.geometric_cores
