import AllDiameter
import DistanceRows

namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Finset EuclideanGeometry
open scoped Classical

set_option maxHeartbeats 1200000 in
/-- Seven sites at three distances, all incident to diameters, see two
partners at each distance. Their squared-distance row sums are constant. -/
theorem seven_spanning_row_profile (A : Finset Plane) (hn : A.card=7)
    {a b D : ℝ} (ha : 0<a) (hab : a<b) (hbD : b<D)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D)
    (diam : ∀ x ∈ A, ∃ y ∈ A, dist x y=D)
    (spec : ∀ x ∈ A, ∀ y ∈ A, x≠y → dist x y=a ∨ dist x y=b ∨ dist x y=D) :
    ∀ x ∈ A, (A.filter (fun y => dist x y=a)).card=2 ∧
      (A.filter (fun y => dist x y=b)).card=2 ∧ (A.filter (fun y => dist x y=D)).card=2 ∧
      (∑ y ∈ A, sqDist x y)=2*(a^2+b^2+D^2) := by
  classical
  let row (x : Plane) (s : ℝ) := A.filter (fun y => dist x y=s)
  have hD := (ha.trans hab).trans hbD
  have abD := hab.trans hbD
  have small (x : Plane) (hx : x∈A) (s : ℝ) (hs : s<D) : (row x s).card≤2 := by
    obtain ⟨z,hz,hxz⟩ := diam x hx
    have sup := Erdos132.DiameterArc.support_chart_of_diameter A x z D hD hxz (fun y hy => upper y hy z hz)
    apply le_trans _ (Erdos132.DiameterArc.diameter_fiber_of_support_chart A x s D hs upper sup)
    apply card_le_card
    intro y hy
    have h := mem_filter.mp hy
    exact mem_filter.mpr ⟨h.1,h.2,diam _ h.1⟩
  have disj (x : Plane) (r s : ℝ) (ne : r≠s) : Disjoint (row x r) (row x s) := by
    exact disjoint_left.mpr (fun _ hr hs => ne ((mem_filter.mp hr).2.symm.trans (mem_filter.mp hs).2))
  have partition (x : Plane) (hx : x∈A) : A.erase x=row x a ∪ row x b ∪ row x D := by
    ext y
    simp only [row,mem_erase,mem_union,mem_filter]
    constructor
    · rintro ⟨hyx,hy⟩
      rcases spec x hx y hy hyx.symm with h|h|h
      · exact Or.inl (Or.inl ⟨hy,h⟩)
      · exact Or.inl (Or.inr ⟨hy,h⟩)
      · exact Or.inr ⟨hy,h⟩
    · rintro ((⟨hy,h⟩|⟨hy,h⟩)|⟨hy,h⟩) <;> refine ⟨?_,hy⟩ <;> rintro rfl <;>
        rw [dist_self] at h <;> linarith
  have split (x : Plane) (hx : x∈A) : (row x a).card+(row x b).card+(row x D).card=6 := by
    have h := congrArg Finset.card (partition x hx)
    rw [card_erase_of_mem hx,hn,card_union_of_disjoint
      (disjoint_union_left.mpr ⟨disj x a D abD.ne,disj x b D hbD.ne⟩),
      card_union_of_disjoint (disj x a b hab.ne)] at h
    exact h.symm
  have lower (x : Plane) (hx : x∈A) : 2≤(row x D).card := by
    have h₁ := small x hx a abD
    have h₂ := small x hx b hbD
    have h₃ := split x hx
    omega
  let E := A.offDiag.filter (fun p => dist p.1 p.2=D)
  have total : (∑ x ∈ A, (row x D).card) ≤ 14 := calc
    _ ≤ ∑ x ∈ A, (E.filter (fun p => p.1=x)).card := by
      apply sum_le_sum
      intro x hx
      apply card_le_card_of_injOn (fun y : Plane => (x,y))
      · intro y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        have hxy : x≠y := by rintro rfl; rw [dist_self] at he; linarith
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hxy⟩,he⟩,rfl⟩
      · intro y _ z _ he
        exact congrArg Prod.snd he
    _ = E.card := (card_eq_sum_card_fiberwise (f := Prod.fst)
      (fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1)).symm
    _ ≤ 14 := by simpa only [hn] using Erdos132.DiameterArc.diameter_edges A D hD upper
  have rowWeight (x : Plane) (s : ℝ) :
      (∑ y ∈ row x s, sqDist x y)=((row x s).card : ℝ)*s^2 := calc
    _ = ∑ _y ∈ row x s, s^2 := by
      apply sum_congr rfl
      intro y hy
      rw [sqDist,(mem_filter.mp hy).2]
    _ = _ := by simp
  intro x hx
  have others : 12 ≤ ∑ y ∈ A.erase x, (row y D).card := calc
    12 = ∑ _y ∈ A.erase x, 2 := by simp [card_erase_of_mem hx,hn]
    _ ≤ _ := sum_le_sum (fun y hy => lower y (mem_of_mem_erase hy))
  have eraseTotal := sum_erase_add A (fun y => (row y D).card) hx
  have hL := lower x hx
  have hC : (row x D).card=2 := by omega
  have hA := small x hx a abD
  have hB := small x hx b hbD
  have hS := split x hx
  have hra : (row x a).card=2 := by omega
  have hrb : (row x b).card=2 := by omega
  refine ⟨hra,hrb,hC,?_⟩
  rw [← sum_erase_add A (fun y => sqDist x y) hx,partition x hx,
    sum_union (disjoint_union_left.mpr ⟨disj x a D abD.ne,disj x b D hbD.ne⟩),
    sum_union (disj x a b hab.ne),rowWeight,rowWeight,rowWeight,hra,hrb,hC]
  simp [sqDist] <;> ring

/-- A diameter-spanning seven-site set with three distances is concyclic. -/
theorem seven_spanning_circle (A : Finset Plane) (hn : A.card=7)
    {a b D : ℝ} (ha : 0<a) (hab : a<b) (hbD : b<D)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D) (diam : ∀ x ∈ A, ∃ y ∈ A, dist x y=D)
    (spec : ∀ x ∈ A, ∀ y ∈ A, x≠y → dist x y=a ∨ dist x y=b ∨ dist x y=D) :
    ∃ C : Sphere Plane, ∀ x ∈ A, x∈C := by
  have rows := seven_spanning_row_profile A hn ha hab hbD upper diam spec
  apply Erdos132.DistanceRows.on_circle_of_constant_rows A (card_pos.mp (by omega))
  intro p hp q hq
  exact (rows p hp).2.2.2.trans (rows q hq).2.2.2.symm

end Erdos132.DiameterSeparation
#print axioms Erdos132.DiameterSeparation.seven_spanning_row_profile
#print axioms Erdos132.DiameterSeparation.seven_spanning_circle
