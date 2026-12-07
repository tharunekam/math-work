import FivePositiveRatio
import ForeignRatioClassification

namespace Erdos132.ForeignRatioClassification
open Erdos132.PlanarGram Finset

theorem three_le {K : Subfield ℝ} {x : ℝ} {n : ℕ} (A : Admits K x n) : 3≤n := by
  classical
  obtain ⟨S,M,hs,_,⟨e,he,frozen⟩,⟨f,hf,marked⟩,_,_⟩ := A
  obtain ⟨ea,eb,ne⟩ := mem_offDiag.mp he
  obtain ⟨fa,fb,nf⟩ := mem_offDiag.mp hf
  have hit : ∃z∈S,z≠e.1 ∧ z≠e.2 := by
    by_cases a : f.1=e.1 ∨ f.1=e.2
    · by_cases b : f.2=e.1 ∨ f.2=e.2
      · rcases a with a|a <;> rcases b with b|b
        · exact (nf (a.trans b.symm)).elim
        · exact (frozen (by simpa only [a,b] using marked)).elim
        · exact (frozen (by simpa only [a,b,dist_comm e.2 e.1] using marked)).elim
        · exact (nf (a.trans b.symm)).elim
      · exact ⟨f.2,fb,fun h => b (Or.inl h),fun h => b (Or.inr h)⟩
    · exact ⟨f.1,fa,fun h => a (Or.inl h),fun h => a (Or.inr h)⟩
  obtain ⟨z,hz,za,zb⟩ := hit
  have sub : ({z,e.1,e.2} : Finset Plane) ⊆ S := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact hz
    rcases mem_insert.mp hq with rfl|hq
    · exact ea
    exact (mem_singleton.mp hq).symm ▸ eb
  have size : ({z,e.1,e.2} : Finset Plane).card=3 := by simp [za,zb,ne]
  simpa only [size,hs] using card_le_card sub

theorem small (K : Subfield ℝ) (x : ℝ) (pos : 0<x) (away : x∉K) {n : ℕ}
    (lo : 3≤n) (hi : n≤5) : Admits K x n := by
  classical
  obtain ⟨_,P,_,_,_,_,inj,_,classified,e01,e03⟩ := FivePositiveRatio.every_ratio K x pos away
  let B : Finset (Fin 5) := if n=3 then {0,1,3} else if n=4 then {0,1,2,3} else univ
  have shape : B.card=n ∧ (0:Fin 5)∈B ∧ (1:Fin 5)∈B ∧ (3:Fin 5)∈B := by
    have cases : n=3 ∨ n=4 ∨ n=5 := by omega
    rcases cases with rfl|rfl|rfl <;> decide
  let S := B.image P
  let M := (S.offDiag.image (fun e => dist e.1 e.2)).filter (fun d => d^2∉K)
  have iff_mem (e : Plane×Plane) (he : e∈S.offDiag) : dist e.1 e.2∈M ↔ sqDist e.1 e.2∉K :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_image.mpr ⟨e,he,rfl⟩,h⟩⟩
  have p0 : P 0∈S := mem_image.mpr ⟨0,shape.2.1,rfl⟩
  have p1 : P 1∈S := mem_image.mpr ⟨1,shape.2.2.1,rfl⟩
  have p3 : P 3∈S := mem_image.mpr ⟨3,shape.2.2.2,rfl⟩
  have fixed : (P 0,P 1)∈S.offDiag := mem_offDiag.mpr ⟨p0,p1,inj.ne (by decide)⟩
  have moved : (P 0,P 3)∈S.offDiag := mem_offDiag.mpr ⟨p0,p3,inj.ne (by decide)⟩
  refine ⟨S,M,(card_image_of_injective B inj).trans shape.1,?_,
    ⟨_,fixed,fun yes => (iff_mem _ fixed).mp yes e01⟩,⟨_,moved,(iff_mem _ moved).mpr e03⟩,?_,?_⟩
  · intro zero
    exact (mem_filter.mp zero).2 (by simpa using K.zero_mem)
  · intro e he no
    exact Classical.byContradiction (fun out => no ((iff_mem e he).mpr out))
  · intro e he yes
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp he
    obtain ⟨i,_,ei⟩ := mem_image.mp ha
    obtain ⟨j,_,ej⟩ := mem_image.mp hb
    have cls := classified i j
    rw [ei,ej] at cls
    exact cls.resolve_left ((iff_mem e he).mp yes)

theorem all_sizes (K : Subfield ℝ) (x : ℝ) (pos : 0<x) (away : x∉K) (n : ℕ) :
    Admits K x n ↔ 3≤n ∧ (n≤5 ∨ ∃s t : K,0<(s:ℝ) ∧ 0<(t:ℝ) ∧ x^2-(s:ℝ)*x+(t:ℝ)=0) := by
  constructor
  · intro h
    refine ⟨three_le h,?_⟩
    by_cases size : n≤5
    · exact Or.inl size
    · exact Or.inr ((iff_quadratic K x pos away n (by omega)).mp h)
  · rintro ⟨hn,smallSize|q⟩
    · exact small K x pos away hn smallSize
    · by_cases size : n≤5
      · exact small K x pos away hn size
      · exact (iff_quadratic K x pos away n (by omega)).mpr q

end Erdos132.ForeignRatioClassification
#print axioms Erdos132.ForeignRatioClassification.three_le
#print axioms Erdos132.ForeignRatioClassification.small
#print axioms Erdos132.ForeignRatioClassification.all_sizes
