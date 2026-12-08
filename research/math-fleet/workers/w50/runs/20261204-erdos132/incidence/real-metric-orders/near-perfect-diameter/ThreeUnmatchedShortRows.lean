import ThreeUnmatchedExtremalCore

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open OMA.S_erdos_132 (rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PinnedIncidences (deg neighbors row)

/-- The entire short-distance incidence deficit at a physical matching endpoint.
For a site with exactly one internal diameter mate the total deficit is two. -/
theorem three_unmatched_short_row (S : Finset Plane) (m : ℕ) (many : 6≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1)
    (x : Plane) (xt : x∈ends a) :
    (∀c∈(spectrum S).erase D,deg (ends a) x c≤2) ∧
    (∑c∈(spectrum S).erase D,(2-deg (ends a) x c))=1+deg (ends a) x D := by
  classical
  let T := ends a
  let B := (spectrum S).erase D
  have sub : T⊆S := ends_subset inside
  have cov := covered_ends pairs
  have cap : ∀p∈T,∀q∈T,dist p q≤D := fun p hp q hq=>upper p (sub hp) q (sub hq)
  obtain ⟨q,hq,hit⟩ := cov x xt
  have dp : 0<D := by
    let i : Fin m := ⟨0,by omega⟩
    have ne : a (i,false)≠a (i,true) := fun e=>Bool.false_ne_true (congrArg Prod.snd (a.injective e))
    exact (pairs i) ▸ dist_pos.mpr ne
  have diff : x≠q := by intro e; rw [e,dist_self] at hit; linarith
  have Dmem : D∈spectrum S := mem_image.mpr ⟨(x,q),mem_offDiag.mpr ⟨sub xt,sub hq,diff⟩,hit⟩
  obtain ⟨same,count⟩ := three_unmatched_core_spectrum S m many size D a inside pairs upper scarce
  have bsize : B.card=m := by
    dsimp only [B]; rw [card_erase_of_mem Dmem,←same,count]
  have range (c : ℝ) (hc : c∈B) : deg T x c≤2 := by
    obtain ⟨ne,old⟩ := mem_erase.mp hc
    have pos := Erdos132.CollinearRare.realized_pos old
    obtain ⟨⟨u,v⟩,off,e⟩ := mem_image.mp old
    obtain ⟨us,vs,_⟩ := mem_offDiag.mp off
    have lt : c<D := lt_of_le_of_ne (e ▸ upper u us v vs) ne
    have inc : neighbors T x c⊆T.filter (fun y=>dist x y=c) := by
      intro y hy
      obtain ⟨h,eq⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_erase.mp h).2,eq⟩
    exact (card_le_card inc).trans (Erdos132.DiametralSites.short_degree pos lt cap cov xt)
  have total := row T xt
  change ∑c∈spectrum (ends a),deg T x c=(ends a).card-1 at total
  rw [same,ends_card] at total
  have split := Finset.sum_erase_add (spectrum S) (fun c=>deg T x c) Dmem
  change (∑c∈B,deg T x c)+deg T x D=∑c∈spectrum S,deg T x c at split
  have saturate : (∑c∈B,(deg T x c+(2-deg T x c)))=∑_c∈B,2 := by
    apply sum_congr rfl
    intro c hc
    have h := range c hc
    omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,bsize] at saturate
  refine ⟨range,?_⟩
  change (∑c∈B,(2-deg T x c))=1+deg T x D
  omega

/-- Every clean endpoint has exactly one omitted hue (all other hues twice)
or exactly two singly represented hues (all other hues twice). -/
theorem clean_short_row_types (B : Finset ℝ) (n : ℝ→ℕ) (bound : ∀c∈B,n c≤2)
    (mass : (∑c∈B,(2-n c))=2) :
    2*(B.filter (fun c=>n c=0)).card+(B.filter (fun c=>n c=1)).card=2 ∧
    ((B.filter (fun c=>n c=0)).card=1 ∧ (B.filter (fun c=>n c=1)).card=0 ∨
     (B.filter (fun c=>n c=0)).card=0 ∧ (B.filter (fun c=>n c=1)).card=2) := by
  classical
  have expand : (∑c∈B,(2-n c)) =
      ∑c∈B,((if n c=0 then 2 else 0)+(if n c=1 then 1 else 0)) := by
    apply sum_congr rfl
    intro c hc
    have cap := bound c hc
    split <;> split <;> omega
  have zero : (∑c∈B,if n c=0 then 2 else 0)=(B.filter (fun c=>n c=0)).card*2 := by
    rw [←Finset.sum_filter]
    simp [nsmul_eq_mul]
  have one : (∑c∈B,if n c=1 then 1 else 0)=(B.filter (fun c=>n c=1)).card := by
    rw [←Finset.sum_filter]
    simp
  rw [sum_add_distrib,zero,one] at expand
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.three_unmatched_short_row
#print axioms Erdos132.NearPerfectMatching.clean_short_row_types
