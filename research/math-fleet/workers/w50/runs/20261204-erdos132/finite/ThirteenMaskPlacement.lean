import ThirteenMaskGeometry
import ScarceColourCover

namespace Erdos132.ThirteenMaskPlacement

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.ThirteenMatchings

private noncomputable def pairMap (f : Vertex ↪ Plane) : (Vertex × Vertex) ↪ (Plane × Plane) where
  toFun p := (f p.1,f p.2)
  inj' := by
    intro p q h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

private theorem off_map (f : Vertex ↪ Plane) (S : Finset Vertex) :
    (S.map f).offDiag = S.offDiag.map (pairMap f) := by
  classical
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨(i,j),mem_offDiag.mpr ⟨hi,hj,fun eq => ne (congrArg f eq)⟩,rfl⟩
  · intro h
    obtain ⟨⟨i,j⟩,edge,e⟩ := mem_map.mp h
    obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp edge
    change (f i,f j)=(x,y) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact mem_offDiag.mpr ⟨mem_map.mpr ⟨i,hi,rfl⟩,mem_map.mpr ⟨j,hj,rfl⟩,f.injective.ne ne⟩

private theorem weighted (f : Vertex ↪ Plane) (S : Finset Vertex) (d : ℝ) (L : Finset ℕ)
    (labels : ∀ i j : Vertex, i ≠ j → (dist (f i) (f j)=d ↔ edgeCode (i,j) ∈ L)) :
    pairMultiplicity (S.map f) d = (∑ e ∈ L, (edgePairs S e).card)/2 := by
  classical
  let T := S.offDiag.filter fun p => dist (f p.1) (f p.2)=d
  have image_in : ∀ p ∈ T, edgeCode p ∈ L := by
    intro p hp
    obtain ⟨edge,value⟩ := mem_filter.mp hp
    exact (labels p.1 p.2 (mem_offDiag.mp edge).2.2).mp value
  have decompose : T.card = ∑ e ∈ L, (T.filter fun p => edgeCode p=e).card :=
    card_eq_sum_card_fiberwise (f := edgeCode) image_in
  have fiber {e : ℕ} (he : e ∈ L) : T.filter (fun p => edgeCode p=e) = edgePairs S e := by
    ext p
    simp only [T,edgePairs,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨edge,code⟩
      exact ⟨⟨edge,(labels p.1 p.2 (mem_offDiag.mp edge).2.2).mpr (code.symm ▸ he)⟩,code⟩
  unfold pairMultiplicity
  rw [off_map,filter_map,card_map]
  change T.card / 2 = _
  rw [decompose]
  congr 1
  exact sum_congr rfl fun e he => congrArg Finset.card (fiber he)

/-- A normalized four-edge matching controls the second colour multiplicity
on every nine-site transversal. The labels are unordered endpoint masks. -/
theorem four_frequency {f : Vertex ↪ Plane} {t : ℝ} {a b c d v : ℕ}
    (hv : v ∈ transversals) (ha : a ∈ edges) (hb : b ∈ edges) (hc : c ∈ edges) (hd : d ∈ edges)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (second : ∀ i j : Vertex, i ≠ j →
      (dist (f i) (f j)=t ↔ edgeCode (i,j) ∈ ({a,b,c,d} : Finset ℕ))) :
    pairMultiplicity ((kept v).map f) t = countAfter v a b c d := by
  classical
  rw [weighted f (kept v) t _ second]
  have ac := lt_trans ab bc
  have bd := lt_trans bc cd
  have ad := lt_trans ac cd
  simp only [Finset.sum_insert,Finset.sum_singleton,mem_insert,mem_singleton,
    ab.ne,bc.ne,cd.ne,ac.ne,bd.ne,ad.ne,or_self,not_false_eq_true,
    directed_count hv ha,directed_count hv hb,directed_count hv hc,directed_count hv hd]
  unfold countAfter
  cases disjoint v a <;> cases disjoint v b <;> cases disjoint v c <;> cases disjoint v d <;> decide

/-- The ordinary Euclidean nine-point core extracted from a normalized pair
of four-edge matching colours. The disappearing colour is absent, and the
surviving colour occurs on exactly one or two unordered pairs. -/
theorem normalized_nine_core {f : Vertex ↪ Plane} {u t : ℝ} {a b c d : ℕ}
    (levels : (spectrum (univ.map f)).card ≤ 7) (realized : u ∈ spectrum (univ.map f))
    (first : ∀ i j : Vertex, i ≠ j → (dist (f i) (f j)=u ↔ edgeCode (i,j) ∈ fixed))
    (second : ∀ i j : Vertex, i ≠ j →
      (dist (f i) (f j)=t ↔ edgeCode (i,j) ∈ ({a,b,c,d} : Finset ℕ)))
    (tested : checkSecond a = true) (ha : a ∈ edges) (hb : b ∈ edges) (hc : c ∈ edges) (hd : d ∈ edges)
    (ab : a<b) (bc : b<c) (cd : c<d)
    (pab : disjoint a b = true) (pac : disjoint a c = true) (pad : disjoint a d = true)
    (pbc : disjoint b c = true) (pbd : disjoint b d = true) (pcd : disjoint c d = true) :
    ∃ B ⊆ univ.map f, B.card=9 ∧ (spectrum B).card≤6 ∧ u ∉ spectrum B ∧
      (pairMultiplicity B t=1 ∨ pairMultiplicity B t=2) := by
  classical
  obtain ⟨v,hv,frequency⟩ := extract tested hb hc hd ab bc cd pab pac pad pbc pbd pcd
  obtain ⟨nine,cut,meaning⟩ := mask_facts hv
  let B := (kept v).map f
  have inside : B ⊆ univ.map f := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have absent : u ∉ spectrum B := by
    intro hu
    obtain ⟨⟨x,y⟩,edge,value⟩ := mem_image.mp hu
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp edge
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    have ij := fun eq => ne (congrArg f eq)
    have no := cut _ ((first i j ij).mp value)
    have yes := (meaning i j).mpr ⟨hi,hj⟩
    exact Bool.noConfusion (no.symm.trans yes)
  have restrict : spectrum B ⊆ (spectrum (univ.map f)).erase u := by
    intro z hz
    obtain ⟨⟨x,y⟩,xy,value⟩ := mem_image.mp hz
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp xy
    exact mem_erase.mpr ⟨fun h => absent (h ▸ hz),
      mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨inside hx,inside hy,ne⟩,value⟩⟩
  have bound := card_le_card restrict
  rw [card_erase_of_mem realized] at bound
  have freq := four_frequency hv ha hb hc hd ab bc cd second
  refine ⟨B,inside,by simpa only [B,card_map] using nine,by omega,absent,?_⟩
  change pairMultiplicity ((kept v).map f) t=1 ∨ pairMultiplicity ((kept v).map f) t=2
  rw [freq]
  exact frequency

end Erdos132.ThirteenMaskPlacement
#print axioms Erdos132.ThirteenMaskPlacement.four_frequency
#print axioms Erdos132.ThirteenMaskPlacement.normalized_nine_core
