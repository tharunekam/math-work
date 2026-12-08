import ElevenEightLinkGeometry
import FieldCatalogueEmbedding

noncomputable section
namespace Erdos132.ElevenEightPhysicalFrequency
open Finset Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ElevenEightRootLinks
open Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open OMA.S_erdos_132 (pairMultiplicity)

def table (q : Chart) (w : Fin 3→ℕ) (k : ℕ) : Finset (Fin 11×Fin 11) :=
  Finset.univ.filter fun e=>e.1≠e.2 ∧
    squared q (w 0) (w 1) (w 2) (min e.1.val e.2.val) (max e.1.val e.2.val)=
      gram q*q.old.getD k 0

def site (x : ℕ→Plane) (outside : Fin 3→Plane) (i : Fin 11) : Plane :=
  if hi : i.val<8 then x i.val else outside ⟨i.val-8,by omega⟩

/-- Each entry in the numerical eleven-point array has the physical squared
distance it records, in a single scale, including the three exterior links. -/
theorem measure {q : Chart} {w : Fin 3→ℕ} {x : ℕ→Plane} {p : Fin 3→Plane} {s : ℝ}
    (old : ∀i j : Fin 8,sqDist (x i.val) (x j.val)=s*(core q i.val j.val:ℝ))
    (rows : ∀i : Fin 3,∀j : Fin 8,sqDist (p i) (x j.val)=s*(spoke q (w i) j.val:ℝ))
    (peers : ∀i j : Fin 3,(gram q:ℝ)*sqDist (p i) (p j)=s*(link q (w i) (w j):ℝ))
    (i j : Fin 11) (ij : i<j) :
    (gram q:ℝ)*sqDist (site x p i) (site x p j)=
      s*(squared q (w 0) (w 1) (w 2) i.val j.val:ℝ) := by
  have arm (k : Fin 3) : [w 0,w 1,w 2].getD k.val 0=w k := by fin_cases k <;> rfl
  have lt : i.val<j.val := ij
  by_cases j8 : j.val<8
  · have i8 : i.val<8 := by omega
    simp only [site,dif_pos i8,dif_pos j8,squared,if_pos j8,Int.cast_mul]
    rw [old ⟨i.val,i8⟩ ⟨j.val,j8⟩]
    ring
  · let b : Fin 3 := ⟨j.val-8,by omega⟩
    have atB : [w 0,w 1,w 2].getD (j.val-8) 0=w b := arm b
    by_cases i8 : i.val<8
    · simp only [site,dif_pos i8,dif_neg j8,squared,if_neg j8,if_pos i8,atB,Int.cast_mul]
      have op : sqDist (x i.val) (p b)=sqDist (p b) (x i.val) := by simp only [sqDist,dist_comm (x i.val) (p b)]
      rw [op,rows b ⟨i.val,i8⟩]
      ring
    · let a : Fin 3 := ⟨i.val-8,by omega⟩
      have atA : [w 0,w 1,w 2].getD (i.val-8) 0=w a := arm a
      simpa only [site,dif_neg i8,dif_neg j8,squared,if_neg j8,if_neg i8,atA,atB] using peers a b

/-- Surjective numbering of the sites suffices for a certified upper bound.
The result uses the catalogue's actual unordered distance multiplicity. -/
theorem upper {q : Chart} {w : Fin 3→ℕ} {A : Finset Plane} {x : ℕ→Plane}
    {p : Fin 3→Plane} {s d : ℝ} (sp : 0<s) (k : ℕ)
    (value : d^2=s*(q.old.getD k 0:ℝ))
    (onto : ∀a∈A,∃i : Fin 11, site x p i=a)
    (entries : ∀i j : Fin 11,i<j →
      (gram q:ℝ)*sqDist (site x p i) (site x p j)=s*(squared q (w 0) (w 1) (w 2) i.val j.val:ℝ)) :
    pairMultiplicity A d≤(table q w k).card/2 := by
  classical
  let points (e : Fin 11×Fin 11) := (site x p e.1,site x p e.2)
  have pick {i j : Fin 11} (lt : i<j) (hit : dist (site x p i) (site x p j)=d) :
      squared q (w 0) (w 1) (w 2) i.val j.val=gram q*q.old.getD k 0 := by
    have e := entries i j lt
    simp only [sqDist,hit,value] at e
    have cancel : s*(squared q (w 0) (w 1) (w 2) i.val j.val:ℝ)=s*((gram q*q.old.getD k 0:ℤ):ℝ) := by
      rw [←e,Int.cast_mul]
      ring
    exact_mod_cast ((mul_left_cancel₀ sp.ne' cancel) :
      (squared q (w 0) (w 1) (w 2) i.val j.val:ℝ)=((gram q*q.old.getD k 0:ℤ):ℝ))
  have cover : A.offDiag.filter (fun e=>dist e.1 e.2=d)⊆(table q w k).image points := by
    rintro ⟨a,b⟩ h
    obtain ⟨edge,distEq⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb,diff⟩ := Finset.mem_offDiag.mp edge
    obtain ⟨i,rfl⟩ := onto a ha
    obtain ⟨j,rfl⟩ := onto b hb
    have ne : i≠j := fun eq=>diff (congrArg (site x p) eq)
    refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,?_⟩,rfl⟩
    rcases lt_or_gt_of_ne ne with lt|gt
    · simpa only [min_eq_left (show i.val≤j.val from lt.le),max_eq_right (show i.val≤j.val from lt.le)] using pick lt distEq
    · have opp : dist (site x p j) (site x p i)=d := (dist_comm _ _).trans distEq
      simpa only [min_eq_right (show j.val≤i.val from gt.le),max_eq_left (show j.val≤i.val from gt.le)] using pick gt opp
  have le := (Finset.card_le_card cover).trans Finset.card_image_le
  change (A.offDiag.filter (fun e=>dist e.1 e.2=d)).card/2≤(table q w k).card/2
  omega

/-- Eight indexed core sites followed by a numbering of the three remaining
sites cover the complete canonical configuration. -/
theorem cover {A : Finset Plane} {x : ℕ→Plane} {p : Fin 3→Plane}
    (list : ∀z∈A\physicalCore 8 x,∃i : Fin 3,p i=z) :
    ∀z∈A,∃i : Fin 11,site x p i=z := by
  classical
  intro z hz
  by_cases old : z∈physicalCore 8 x
  · obtain ⟨i,hi,ei⟩ := mem_physicalCore.mp old
    exact ⟨⟨i,by omega⟩,by simpa only [site,dif_pos hi] using ei⟩
  · obtain ⟨i,ei⟩ := list z (Finset.mem_sdiff.mpr ⟨hz,old⟩)
    let j : Fin 11 := ⟨8+i.val,by omega⟩
    have large : ¬j.val<8 := by dsimp [j]; omega
    have index : (⟨j.val-8,by dsimp [j]; omega⟩:Fin 3)=i := Fin.ext (by dsimp [j]; omega)
    exact ⟨j,by simpa only [site,dif_neg large,index] using ei⟩

end Erdos132.ElevenEightPhysicalFrequency
#print axioms Erdos132.ElevenEightPhysicalFrequency.measure
#print axioms Erdos132.ElevenEightPhysicalFrequency.upper
