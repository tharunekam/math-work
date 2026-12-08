import CommonGenuineTrilinearDictionary
import DenseGenuineOriginalHeightFibers

namespace E138Regularity.PhysicalProbeSampling
open Finset Complex E138Regularity.Higher
open scoped BigOperators

def actualOriginalDirectionHeight {V Z : Type*} [AddCommGroup V] (o : V) : V × Z ≃ V × Z where
  toFun t := (o+t.1,t.2)
  invFun t := (t.1-o,t.2)
  left_inv t := by apply Prod.ext <;> dsimp <;> first | abel | rfl
  right_inv t := by apply Prod.ext <;> dsimp <;> first | abel | rfl

/-- Every retained input of a single transverse generator-vector model
has a positive density of genuine original heights at its own direction.
The model domain is large independently of the field. -/
theorem thick_common_genuine_trilinear_dictionary {p q : ℕ} [Fact p.Prime] {I : Type*}
    (D : Finset ((Fin 2 → ZMod p) × ZMod p)) (F : (Fin 2 → ZMod p) → ZMod p → I → ZMod q)
    (c : TruePhysicalChartPackage 1 p I q) (v : ℕ) (r : ℝ) {δ : ℝ} (dp : 0<δ)
    (g : c.genuine D F [Equiv.swap (0 : Fin 2) 0,Equiv.swap (0 : Fin 2) 1] v r)
    (size : δ*((p:ℝ)^2*p)≤(c.sites.card:ℝ)/(2:ℝ)^c.models.length) :
    ∃ (B : Finset (Fin c.models.length)) (H : Finset (Fin 2 → ZMod p)),
      H ⊆ c.directions ∧ δ/2*(p:ℝ)^2≤H.card ∧
      (∀ h ∈ H, δ/2*(p:ℝ)≤(c.heights h).card) ∧
      (∀ i w, IsAddFreimanHom 6 {x | Function.update w i x ∈ H} Set.univ
        (fun x (j : B) => AddChar.zmodAddEquiv.symm ((c.models.get j.1).2 (Function.update w i x)))) ∧
      ∀ h ∈ H, ∀ χ ∈ c.generators h, ∃ j : B, χ=(c.models.get j.1).2 h := by
  classical
  obtain ⟨B,S,T,src,dirs,pop,_,proj,laws,modes⟩ := common_genuine_trilinear_dictionary D F c v r g
  let e := actualOriginalDirectionHeight (Z:=ZMod p) c.origin
  have den : δ*(Fintype.card ((Fin 2 → ZMod p) × ZMod p):ℝ)≤T.card := by
    simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_pow]
      using size.trans pop
  obtain ⟨H,hden,thick⟩ := dense_genuine_original_height_fibers e T dp den
  have height (h : Fin 2 → ZMod p) (hh : h ∈ H) :
      δ/2*(p:ℝ)≤(frequencyFiber e T h).card := by simpa only [ZMod.card] using thick h hh
  have actual (h : Fin 2 → ZMod p) (z : ZMod p) (hz : z ∈ frequencyFiber e T h) :
      (c.origin+h,z) ∈ T := (mem_filter.mp hz).2
  have sub : H ⊆ S := by
    intro h hh
    have positive : 0<(frequencyFiber e T h).card := by
      exact_mod_cast (lt_of_lt_of_le (mul_pos (div_pos dp (by norm_num)) (by exact_mod_cast (Fact.out : p.Prime).pos))
        (height h hh))
    obtain ⟨z,hz⟩ := card_pos.mp positive
    simpa only [add_sub_cancel_left] using proj _ (actual h z hz)
  have spec := (original_anchored_physical_sites c.origin c.directions c.heights D g.2.2.2.1).2.2
  refine ⟨B,H,fun h hh => dirs (sub hh),?_,?_,?_,fun h hh => modes h (sub hh)⟩
  · simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using hden
  · intro h hh
    apply (height h hh).trans
    have lift : frequencyFiber e T h ⊆ c.heights h := by
      intro z hz
      have given := ((spec (c.origin+h) z).mp (src (actual h z hz))).2
      simpa only [add_sub_cancel_left] using given
    exact_mod_cast Finset.card_le_card lift
  · intro i w
    exact IsAddFreimanHom.subset (fun _ hh => sub hh) (laws i w) (fun _ _ => Set.mem_univ _)

end E138Regularity.PhysicalProbeSampling
