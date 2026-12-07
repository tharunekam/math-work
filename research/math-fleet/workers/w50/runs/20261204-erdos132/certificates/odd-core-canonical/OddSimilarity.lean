import OddProtectedCore

namespace Erdos132.OddSimilarity

open MarkedCoreTransfer OddProtectedCore
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

theorem pullback (S : Finset Plane) (f : Plane→Plane) (inj : Function.Injective f)
    {scale : ℝ} (pos : 0<scale) (length : ∀x y,dist (f x) (f y)=scale*dist x y) :
    (rareDistances (S.image f)).card≤(rareDistances S).card := by
  classical
  let T := S.image f
  have size : T.card=S.card := Finset.card_image_of_injective _ inj
  let code (d : ℝ) := d/scale
  have mono : Function.Injective code := by
    intro a b eq
    have h := congrArg (fun x : ℝ => x*scale) eq
    simpa [code,pos.ne'] using h
  have into : (rareDistances T).image code⊆rareDistances S := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨sp,_,small⟩ := Finset.mem_filter.mp hu
    obtain ⟨⟨v,w⟩,off,du⟩ := Finset.mem_image.mp sp
    obtain ⟨vt,wt,ne⟩ := Finset.mem_offDiag.mp off
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp vt
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp wt
    have relation : dist x y=code u := by
      apply (eq_div_iff_mul_eq pos.ne').mpr
      rw [mul_comm,←length,du]
    have realized : code u∈spectrum S := Finset.mem_image.mpr
      ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,fun h => ne (congrArg f h)⟩,relation⟩
    let g (e : Plane×Plane) := (f e.1,f e.2)
    have gi : Function.Injective g := by
      intro a b h
      exact Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
    have inc : (arcs S (code u)).image g⊆arcs T u := by
      intro e he
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨off,eq⟩ := Finset.mem_filter.mp hab
      obtain ⟨aa,ba,neq⟩ := Finset.mem_offDiag.mp off
      refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨Finset.mem_image_of_mem _ aa,Finset.mem_image_of_mem _ ba,inj.ne neq⟩,?_⟩
      change dist (f a) (f b)=u
      rw [length,eq,mul_comm]
      exact div_mul_cancel₀ u pos.ne'
    have count := Finset.card_le_card inc
    rw [Finset.card_image_of_injective _ gi] at count
    have low : pairMultiplicity S (code u)≤S.card := by
      change (arcs S (code u)).card/2≤S.card
      change (arcs T u).card/2≤T.card at small
      omega
    exact Finset.mem_filter.mpr ⟨realized,CollinearRare.realized_pos realized,low⟩
  have bound := Finset.card_le_card into
  rwa [Finset.card_image_of_injective _ mono] at bound

/-- Any placement of the regular core obtained through a Euclidean similarity.
The conclusion is the upstream rare-distance count on the original point set. -/
theorem canonical {m : ℕ} (large : 8≤m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    (S : Finset Plane) (normalize : Plane→Plane) (inj : Function.Injective normalize)
    {c : ℝ} (pos : 0<c) (length : ∀x y,dist (normalize x) (normalize y)=c*dist x y)
    (contains : marked (2*m+1)⊆S.image normalize) (endpoint : S.card+10≤6*m) :
    2≤(rareDistances S).card := by
  have size := Finset.card_image_of_injective S inj
  exact (OddProtectedCore.canonical large hz contains (by omega)).trans (pullback S normalize inj pos length)

#print axioms pullback
#print axioms canonical

end Erdos132.OddSimilarity
