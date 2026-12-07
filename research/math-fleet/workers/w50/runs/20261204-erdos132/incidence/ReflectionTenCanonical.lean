import ReflectionClassifiedRare
import TenLocalMarkedSupport

namespace Erdos132.ReflectionTenCanonical
open Erdos132.PlanarGram Erdos132.TenLocalMarkedSupport Finset OMA.S_erdos_132
open scoped Classical

noncomputable def graph (A : Finset Plane) (M : Finset ℝ) : Finset (Finset Plane) :=
  (A.offDiag.filter (fun p => dist p.1 p.2∈M)).image (fun p => {p.1,p.2})

private theorem member {A : Finset Plane} {M : Finset ℝ} {p : Plane × Plane}
    (he : p∈A.offDiag) (hm : dist p.1 p.2∈M) : {p.1,p.2}∈graph A M :=
  Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨he,hm⟩,rfl⟩

private theorem inside {A : Finset Plane} {M : Finset ℝ} {e : Finset Plane}
    (he : e∈graph A M) : e⊆A := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨h₁,h₂,_⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
  intro x hx
  rcases Finset.mem_insert.mp hx with eq|eq
  · exact eq.symm ▸ h₁
  · exact (Finset.mem_singleton.mp eq).symm ▸ h₂

theorem restrict (A T : Finset Plane) (M : Finset ℝ) (sub : T⊆A) :
    (graph A M).filter (fun e => e⊆T)=graph T M := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨g,into⟩ := Finset.mem_filter.mp he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp g
    obtain ⟨off,hm⟩ := Finset.mem_filter.mp hp
    have ne := (Finset.mem_offDiag.mp off).2.2
    exact member (Finset.mem_offDiag.mpr ⟨into (by simp),into (by simp),ne⟩) hm
  · intro he
    have into := inside he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨off,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨a,b,ne⟩ := Finset.mem_offDiag.mp off
    exact Finset.mem_filter.mpr ⟨member (Finset.mem_offDiag.mpr ⟨sub a,sub b,ne⟩) hm,into⟩

/-- Local ten-site support information, on the complete original marked
palette even if a particular restriction sees none of its labels, suffices
for the linear lower bound in the exact canonical Erdős 132 statement. -/
theorem quarter (A : Finset Plane) (f : Plane→Plane) (M : Finset ℝ) (h : ℝ)
    (hn : 10≤A.card) (positive : 0<h) (h1 : h≠1) (nonempty : M.Nonempty)
    (realized : ∀d∈M, ∃e∈A.offDiag, dist e.1 e.2=d)
    (measured : ∀e∈A.offDiag, sqDist (f e.1) (f e.2)=
      if dist e.1 e.2∈M then h*sqDist e.1 e.2 else sqDist e.1 e.2)
    (ten : ∀T⊆A, T.card=10 → StarOrFour (graph T M)) :
    A.card≤4*(rareDistances A).card+2 ∧ 2≤(rareDistances A).card := by
  classical
  have global := lift_ten A (graph A M) hn
    (by
      intro e he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      have ne := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
      simp [ne])
    (fun _ => inside)
    (by intro T ta size; rw [restrict A T M ta]; exact ten T ta size)
  have bound : A.card≤4*(rareDistances A).card+2 := by
    apply ReflectionClassifiedRare.quarter A f M h (by omega) positive h1 nonempty realized measured
    rcases global with ⟨c,star⟩|⟨S,small,four⟩
    · left
      obtain ⟨d,hd⟩ := nonempty
      obtain ⟨w,hw,wd⟩ := realized d hd
      have some := member hw (wd.symm ▸ hd)
      refine ⟨c,inside some (star _ some),?_⟩
      intro e he hm
      have hit := star _ (member he hm)
      rcases Finset.mem_insert.mp hit with eq|eq
      · exact Or.inl eq.symm
      · exact Or.inr (Finset.mem_singleton.mp eq).symm
    · right
      refine ⟨S,small,?_⟩
      intro e he hm
      have both := four _ (member he hm)
      exact ⟨both (by simp),both (by simp)⟩
  exact ⟨bound,ReflectionClassifiedRare.two_of_ten hn bound⟩

end Erdos132.ReflectionTenCanonical
#print axioms Erdos132.ReflectionTenCanonical.restrict
#print axioms Erdos132.ReflectionTenCanonical.quarter
