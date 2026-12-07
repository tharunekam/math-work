import PhysicalSpokeDescriptors
import ResidualPhysicalInputs

namespace Erdos132.ResidualResidues

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ExtensionAnchors (det)
open Erdos132.CollinearPalette (lengths squaredLengths)
open Erdos132.ResidualScreen (Triple oldTriples)

def Contact (P : ℕ→Plane) (p : Plane) (old : Finset ℝ) (a b c : ℕ) : Prop :=
  det (P a) (P b) (P c)≠0 ∧
    ((sqDist p (P a)=sqDist p (P b) ∧ sqDist p (P a)=sqDist p (P c)) ∨
     (sqDist p (P a)∈old ∧ sqDist p (P b)∈old ∧ sqDist p (P c)∈old))

private theorem first_swap (a b c : Plane) : det b a c = -det a b c := by
  unfold det
  ring

private theorem last_swap (a b c : Plane) : det a c b = -det a b c := by
  unfold det
  ring

theorem ordered {P : ℕ→Plane} {p : Plane} {old : Finset ℝ} {a b c : ℕ}
    (ha : a<10) (hb : b<10) (hc : c<10) (ok : Contact P p old a b c) :
    ∃ i j h : ℕ, i<j ∧ j<h ∧ h<10 ∧ Contact P p old i j h := by
  have move₁ {u v w : ℕ} (yes : Contact P p old u v w) : Contact P p old v u w := by
    obtain ⟨nz,kinds⟩:=yes
    constructor
    · simpa only [first_swap (P u) (P v) (P w),neg_ne_zero] using nz
    · rcases kinds with ⟨a,b⟩|⟨a,b,c⟩
      · exact Or.inl ⟨a.symm,a.symm.trans b⟩
      · exact Or.inr ⟨b,a,c⟩
  have move₂ {u v w : ℕ} (yes : Contact P p old u v w) : Contact P p old u w v := by
    obtain ⟨nz,kinds⟩:=yes
    constructor
    · simpa only [last_swap (P u) (P v) (P w),neg_ne_zero] using nz
    · rcases kinds with ⟨a,b⟩|⟨a,b,c⟩
      · exact Or.inl ⟨b,a⟩
      · exact Or.inr ⟨a,c,b⟩
  have ab : a≠b := by rintro rfl; exact ok.1 (by unfold det; ring)
  have ac : a≠c := by rintro rfl; exact ok.1 (by unfold det; ring)
  have bc : b≠c := by rintro rfl; exact ok.1 (by unfold det; ring)
  by_cases ab' : a<b
  · by_cases bc' : b<c
    · exact ⟨a,b,c,ab',bc',hc,ok⟩
    · by_cases ac' : a<c
      · exact ⟨a,c,b,ac',by omega,hb,move₂ ok⟩
      · exact ⟨c,a,b,by omega,ab',hb,move₁ (move₂ ok)⟩
  · by_cases ac' : a<c
    · exact ⟨b,a,c,by omega,ac',hc,move₁ ok⟩
    · by_cases bc' : b<c
      · exact ⟨b,c,a,bc',by omega,ha,move₂ (move₁ ok)⟩
      · exact ⟨c,b,a,by omega,by omega,ha,move₁ (move₂ (move₁ ok))⟩

theorem ordered_physical {A B : Finset Plane} {p : Plane} (sub : B⊆A)
    (ten : B.card=10) (width : (lengths A).card≤7)
    (palette : (lengths B).card=5 ∨ (lengths B).card=6) (out : p∈A \ B)
    (P : ℕ→Plane) (enumerate : ∀ a∈B,∃ i<10,P i=a) (rows : List ℕ)
    (hue : ℕ→ℝ) (L : ℝ) (names : ∀ d∈squaredLengths B,∃ z∈rows,hue z=L*d) :
    ∃ i j h : ℕ,i<j ∧ j<h ∧ h<10 ∧ det (P i) (P j) (P h)≠0 ∧
      ∃ k∈oldTriples rows, observes P p L hue (i,j,h) k := by
  obtain ⟨a,ha,b,hb,c,hc,nz,kind⟩ :=
    Erdos132.BarycentricExtensions.physical_contacts sub ten width palette out
  obtain ⟨i,hi,rfl⟩:=enumerate a ha
  obtain ⟨j,hj,rfl⟩:=enumerate b hb
  obtain ⟨h,hh,rfl⟩:=enumerate c hc
  have contact : Contact P p (squaredLengths B) i j h := ⟨nz,kind⟩
  obtain ⟨i,j,h,ij,jh,hlt,nz,kind⟩:=ordered hi hj hh contact
  refine ⟨i,j,h,ij,jh,hlt,nz,?_⟩
  rcases kind with equal|⟨ia,ib,ic⟩
  · exact ⟨none,by simp [oldTriples],equal⟩
  · obtain ⟨x,hx,xe⟩:=names _ ia
    obtain ⟨y,hy,ye⟩:=names _ ib
    obtain ⟨z,hz,ze⟩:=names _ ic
    refine ⟨some (x,y,z),?_,xe,ye,ze⟩
    simp only [oldTriples,List.mem_cons,Option.some.injEq,reduceCtorEq,false_or,
      List.mem_flatMap,List.mem_map]
    exact ⟨x,hx,y,hy,z,hz,rfl⟩

#print axioms ordered
#print axioms ordered_physical

end Erdos132.ResidualResidues
