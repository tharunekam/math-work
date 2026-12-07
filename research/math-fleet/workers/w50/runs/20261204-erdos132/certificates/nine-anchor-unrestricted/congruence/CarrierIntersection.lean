import CarrierComplexAlignment
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Erdos132.EuclideanCarrier.ComplexModel

open Finset
open scoped Classical

noncomputable def sites (p : List Point) (f : Point → ℂ) : Finset ℂ := p.toFinset.image f

noncomputable def pose (r : Bool) (a c : ℂ) (p : Point) : ℂ := a+c*twist r (coord p)

theorem pose_injective (r : Bool) (a : ℂ) {c : ℂ} (nonzero : c≠0) :
    Function.Injective (pose r a c) := by
  intro x y eq
  have h : twist r (coord x)=twist r (coord y) :=
    mul_left_cancel₀ nonzero (add_left_cancel eq)
  apply coord_injective
  cases r with
  | false => exact h
  | true =>
    have twice := congrArg (fun z : ℂ => star z) h
    simpa [twist] using twice

theorem sites_card (p : List Point) (nodup : p.Nodup) (f : Point → ℂ) (inj : Function.Injective f) :
    (sites p f).card=p.length := by
  classical
  rw [sites,card_image_of_injective _ inj,List.toFinset_card_of_nodup nodup]

theorem count_intersection (P A : List Point) (nd : P.Nodup) (F : Point → ℂ) (inj : Function.Injective F) :
    P.countP (fun p => decide (F p∈sites A coord))=((sites P F)∩(sites A coord)).card := by
  classical
  let chosen := P.filter (fun p => decide (F p∈sites A coord))
  have image : chosen.toFinset.image F=sites P F∩sites A coord := by
    ext z
    constructor
    · intro yes
      obtain ⟨p,hp,rfl⟩ := mem_image.mp yes
      have h : p∈P ∧ F p∈sites A coord := by simpa [chosen] using hp
      exact mem_inter.mpr ⟨mem_image.mpr ⟨p,List.mem_toFinset.mpr h.1,rfl⟩,h.2⟩
    · intro yes
      obtain ⟨hp,ha⟩ := mem_inter.mp yes
      obtain ⟨p,mem,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨p,by simpa [chosen] using And.intro (List.mem_toFinset.mp mem) ha,rfl⟩
  rw [←image,card_image_of_injective _ inj,List.toFinset_card_of_nodup (nd.filter _)]
  simp only [chosen,List.countP_eq_length_filter]

theorem marked_membership (A : List Point) (m : Motion) (F : Point → ℂ)
    (action : ∀ z,coord (m.act z)=(denominator:ℂ)*F z) (p : Point) :
    m.act p∈A.map (scaled denominator) ↔ F p∈sites A coord := by
  classical
  have nz : (denominator:ℂ)≠0 := by norm_num [denominator]
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    have e := congrArg coord eq
    rw [coord_scale,action] at e
    exact mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,mul_left_cancel₀ nz e⟩
  · intro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    refine List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,coord_injective ?_⟩
    rw [coord_scale,action,eq]

theorem overlap_eq (P A : List Point) (m : Motion) (F : Point → ℂ)
    (nd : P.Nodup) (inj : Function.Injective F)
    (action : ∀ z,coord (m.act z)=(denominator:ℂ)*F z) :
    overlap (A.map (scaled denominator)) P m=((sites P F)∩(sites A coord)).card := by
  classical
  rw [←count_intersection P A nd F inj]
  apply congrArg (fun g : Point → Bool => P.countP g)
  funext z
  apply Bool.eq_iff_iff.mpr
  simpa only [List.contains_iff_mem,decide_eq_true_eq] using marked_membership A m F action z

private theorem member_index {p : List Point} {v : Point} (h : v∈p) :
    ∃ i : Fin p.length,p.getD i.val (0,0)=v := by
  obtain ⟨i,eq⟩ := List.get_of_mem h
  exact ⟨i,by simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some] using eq⟩

/-- A real plane similarity with the required number of shared sites occurs in
the finite certified motion list. All other points, including those outside the
intersection, have exactly the same continuous and integer images. -/
theorem motion_of_overlap (P A : List Point) (nd : P.Nodup) (k : Nat) (two : 2≤k)
    (allowed : List Motion) (certificate : complete A P k allowed=true)
    (mirror : Bool) (a c : ℂ) (nonzero : c≠0)
    (over : k≤((sites P (pose mirror a c))∩(sites A coord)).card) :
    ∃ m∈allowed,∀ z,coord (m.act z)=(denominator:ℂ)*pose mirror a c z := by
  classical
  let F := pose mirror a c
  have inj : Function.Injective F := pose_injective mirror a nonzero
  have distinct : 1<((sites P F)∩(sites A coord)).card := by
    change k≤((sites P F)∩(sites A coord)).card at over
    omega
  obtain ⟨z,hz,t,ht,ne⟩ := Finset.one_lt_card.mp distinct
  obtain ⟨p,hp,ep⟩ := mem_image.mp (mem_inter.mp hz).1
  obtain ⟨q,hq,eq⟩ := mem_image.mp (mem_inter.mp ht).1
  obtain ⟨x,hx,ex⟩ := mem_image.mp (mem_inter.mp hz).2
  obtain ⟨y,hy,ey⟩ := mem_image.mp (mem_inter.mp ht).2
  obtain ⟨i,atI⟩ := member_index (List.mem_toFinset.mp hp)
  obtain ⟨j,atJ⟩ := member_index (List.mem_toFinset.mp hq)
  have ij : i≠j := by
    intro e
    have pq : p=q := atI.symm.trans ((congrArg (fun k : Fin P.length => P.getD k.val (0,0)) e).trans atJ)
    exact ne (ep.symm.trans ((congrArg F pq).trans eq))
  have xy : x≠y := by
    intro h
    exact ne (ex.symm.trans ((congrArg coord h).trans ey))
  have choose (i j : Fin P.length) (ij : i<j) (x y : Point) (xmem : x∈A) (ymem : y∈A)
      (xy : x≠y) (ex : coord x=F (P.getD i.val (0,0))) (ey : coord y=F (P.getD j.val (0,0))) :
      ∃ m∈allowed,∀ v,coord (m.act v)=(denominator:ℂ)*pose mirror a c v := by
    have r := covers_pair certificate ij j.isLt
    have arithmetic := of_decide_eq_true (Bool.and_eq_true_iff.mp r).1
    let m := alignment mirror (P.getD i.val (0,0)) (P.getD j.val (0,0)) x y
    have exactImage (v) : coord (m.act v)=(denominator:ℂ)*F v :=
      alignment_exact mirror _ _ x y v a c ex ey arithmetic.2
    have hits : k≤overlap (A.map (scaled denominator)) P m := by
      rw [overlap_eq P A m F nd inj exactImage]
      exact over
    exact ⟨m,from_pair r xmem ymem xy mirror hits,exactImage⟩
  have xi : coord x=F (P.getD i.val (0,0)) := by rw [atI]; exact ex.trans ep.symm
  have yj : coord y=F (P.getD j.val (0,0)) := by rw [atJ]; exact ey.trans eq.symm
  rcases lt_or_gt_of_ne ij with lt|gt
  · exact choose i j lt x y (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) xy xi yj
  · exact choose j i gt y x (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hx) xy.symm yj xi

end Erdos132.EuclideanCarrier.ComplexModel
#print axioms Erdos132.EuclideanCarrier.ComplexModel.count_intersection
#print axioms Erdos132.EuclideanCarrier.ComplexModel.overlap_eq
#print axioms Erdos132.EuclideanCarrier.ComplexModel.motion_of_overlap
