import OptionalCenterExtremum
import RareSimilarity
import AllDiameter
import FourSiteSharpness

namespace Erdos132.OptionalCircleAllOrders
open Finset
open CircleIncidence (Plane)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Translate and dilate a finite configuration about a specified circular
center. The pre-existing finite similarity theorem transports all pair counts. -/
theorem rescale {A : Finset Plane} {o : Plane} {s : ℝ} (hs : 0<s)
    (cover : ∀x∈A,x=o ∨ dist o x=s) (c : Plane) {r : ℝ} (hr : 0<r) :
    ∃B : Finset Plane, B.card=A.card ∧ (∀x∈B,x=c ∨ dist c x=r) ∧
      (rareDistances B).card=(rareDistances A).card := by
  classical
  let q := r/s
  have hq : 0<q := div_pos hr hs
  let f (x : Plane) := c+q • (x-o)
  have scale (x y : Plane) : dist (f x) (f y)=q*dist x y := by
    have sub : f x-f y=q • (x-y) := calc
      f x-f y=q • (x-o)-q • (y-o) := by dsimp [f]; abel
      _=q • (x-y) := by rw [←smul_sub]; congr 1 <;> abel
    simp only [dist_eq_norm,sub,norm_smul,Real.norm_eq_abs,abs_of_pos hq]
  have inj : Function.Injective f := by
    intro x y eq
    have same:=scale x y
    rw [eq,dist_self] at same
    exact dist_eq_zero.mp ((mul_eq_zero.mp same.symm).resolve_left hq.ne')
  let F : Plane ↪ Plane := ⟨f,inj⟩
  have fixed : f o=c := by simp [f]
  refine ⟨A.map F,by simp,?_,RareSimilarity.rare_card A F q hq (fun x _ y _ => scale x y)⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  change f y=c ∨ dist c (f y)=r
  rcases cover y hy with rfl | atS
  · exact Or.inl fixed
  · right
    rw [←fixed,scale,atS]
    exact div_mul_cancel₀ _ hs.ne'

/-- The four-site rhombus is the W118/leandromusser example already used
in FourSiteSharpness. Either endpoint of its short common diagonal sees the
other three points on one circle of radius two. -/
theorem four_witness :
    ∃ A : Finset Plane, ∃o : Plane, A.card=4 ∧
      (∀x∈A,x=o ∨ dist o x=2) ∧ (rareDistances A).card=1 := by
  classical
  let o : Plane := !₂[2,0]
  have profile:=FourSiteSharpness.exact_profile
  refine ⟨FourSiteSharpness.sites,o,profile.1,?_,by rw [profile.2.2.2,card_singleton]⟩
  have sides (a b : ℝ) (sq : (2-a)^2+(0-b)^2=4) : dist o (!₂[a,b] : Plane)=2 := by
    rw [EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_two,Real.dist_eq,sq_abs]
    change Real.sqrt ((2-a)^2+(0-b)^2)=2
    rw [sq]
    norm_num
  intro x hx
  simp only [FourSiteSharpness.sites,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact Or.inr (sides 0 0 (by norm_num))
  · exact Or.inl rfl
  · exact Or.inr (sides 3 (Real.sqrt 3) (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]))
  · exact Or.inr (sides 1 (Real.sqrt 3) (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]))

/-- This includes all finite orders. The four-point case is the unique
additional exception to the residue formula valid from order five. -/
def minimum (n : ℕ) := if n=4 then 1 else n/2-(if n%6≤1 then 1 else 0)

def counts (n : ℕ) (o : Plane) (r : ℝ) : Set ℕ :=
  {k | ∃A : Finset Plane, A.card=n ∧ (∀x∈A,x=o ∨ dist o x=r) ∧ (rareDistances A).card=k}

theorem lower {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (cover : ∀x∈A,x=o ∨ dist o x=r) : minimum A.card≤(rareDistances A).card := by
  by_cases many : 5≤A.card
  · rw [minimum,if_neg (by omega : A.card≠4)]
    exact OptionalCenterExtremum.lower hr many cover
  by_cases tiny : A.card<2
  · unfold minimum
    split <;> first | omega | split <;> omega
  have nontrivial:=DiameterArc.one_le_rare_of_two_le_card A (by omega)
  unfold minimum
  split <;> first | omega | split <;> omega

theorem attain (n : ℕ) (o : Plane) {r : ℝ} (hr : 0<r) : minimum n∈counts n o r := by
  classical
  by_cases many : 5≤n
  · obtain ⟨A,ca,geo,qty⟩:=OptionalCenterExtremum.attainable n many o
    obtain ⟨B,cb,loc,rb⟩:=rescale (by norm_num : (0:ℝ)<1) geo o hr
    exact ⟨B,cb.trans ca,loc,by rw [rb,qty,minimum,if_neg (by omega : n≠4)]⟩
  by_cases four : n=4
  · obtain ⟨A,c,size,cover,qty⟩:=four_witness
    obtain ⟨B,cb,loc,rb⟩:=rescale (by norm_num : (0:ℝ)<2) cover o hr
    exact ⟨B,cb.trans (size.trans four.symm),loc,by rw [rb,qty,four] <;> decide⟩
  by_cases empty : n=0
  · subst n
    refine ⟨∅,card_empty,?_,?_⟩
    · simp
    · simp [rareDistances,minimum]
  have hn : 0<n := by omega
  let A:=RegularCircleWitness.model n hn o
  have size : A.card=n := RegularCircleWitness.model_card n hn o
  have geo (y : Plane) (hy : y∈A) : y=o ∨ dist o y=1 :=
    Or.inr (RegularCircleWitness.model_radius hn o hy)
  obtain ⟨B,cb,loc,rb⟩:=rescale (by norm_num : (0:ℝ)<1) geo o hr
  have count : (rareDistances A).card=n/2 := RegularCircleWitness.regular_attains_half hn o
  refine ⟨B,cb.trans size,loc,?_⟩
  rw [rb,count,minimum,if_neg four]
  split <;> omega

/-- Exact finite minimum on a prescribed circle, with or without its
center, at every natural site count and every strictly positive radius. -/
theorem sharp_minimum (n : ℕ) (o : Plane) {r : ℝ} (hr : 0<r) :
    IsLeast (counts n o r) (minimum n) := by
  refine ⟨attain n o hr,?_⟩
  intro k realized
  obtain ⟨A,size,cover,number⟩ := realized
  have bound:=lower hr cover
  rwa [size,number] at bound

end Erdos132.OptionalCircleAllOrders
#print axioms Erdos132.OptionalCircleAllOrders.rescale
#print axioms Erdos132.OptionalCircleAllOrders.four_witness
#print axioms Erdos132.OptionalCircleAllOrders.lower
#print axioms Erdos132.OptionalCircleAllOrders.attain
#print axioms Erdos132.OptionalCircleAllOrders.sharp_minimum
