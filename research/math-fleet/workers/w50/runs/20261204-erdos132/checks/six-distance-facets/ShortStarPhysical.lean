import ShortStarCoverData
import ReflectedSubwordSoundness

namespace Erdos132.ShortStarCover

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)

/-- A single selected pair of distance stars cannot occur physically,
irrespective of its joining distance in the five-color palette. -/
theorem incompatible {b : Erdos132.SevenAnchorPairs.Bank} {g : Ban} (good : g.sound b=true)
    (c : Fin 5) (p : Fin 9 → Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ a,x a≠0)
    (seen : ∀ i j,i<j → sqDist (p i) (p j)=x (colour (k:=5) (pairWord b g.u g.v c) i j)) : False := by
  obtain ⟨w,ok⟩ := witness_for_color good c.isLt
  obtain ⟨bound,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨positiveN,positiveK,width⟩ := of_decide_eq_true bound
  let _ : NeZero w.n := ⟨Nat.ne_of_gt positiveN⟩
  let _ : NeZero w.k := ⟨Nat.ne_of_gt positiveK⟩
  obtain ⟨cert,embedding⟩ := Bool.and_eq_true_iff.mp rest
  exact Erdos132.PackedSubword.excludes_superword width w.cert cert
    (pairWord b g.u g.v c) w.sites w.colors embedding p x inj positive seen

/-- Every realized four-star candidate from the checked 36 tables contributes at
least fourteen pairs of one distance, already on its anchor and spoke edges. -/
theorem heavy_realized_four (ctx : Context) (hctx : ctx∈allContexts) {a b c d : Nat}
    (ha : a∈ctx.bank.stars) (hb : b∈ctx.bank.stars) (hc : c∈ctx.bank.stars) (hd : d∈ctx.bank.stars)
    (order : a<b ∧ b<c ∧ c<d)
    (realizes : ∀ g∈ctx.bans,inFour g a b c d=true →
      ∃ h : Fin 5, ∃ p : Fin 9 → Plane, ∃ x : Fin 5 → ℝ,
      Function.Injective x ∧ (∀ i,x i≠0) ∧
      ∀ i j,i<j → sqDist (p i) (p j)=x (colour (k:=5) (pairWord ctx.bank g.u g.v h) i j)) :
    ∃ hue<5,14≤Erdos132.SevenAnchorPairs.mass ctx.bank a b c d hue := by
  have hv := List.all_eq_true.mp all_valid ctx hctx
  cases h : Erdos132.SevenAnchorPairs.heavy ctx.bank a b c d with
  | true =>
    simpa [Erdos132.SevenAnchorPairs.heavy,List.any_eq_true] using h
  | false =>
    obtain ⟨g,hg,inSet,ok⟩ := forces ctx hv ha hb hc hd order h
    obtain ⟨t,p,x,inj,pos,seen⟩ := realizes g hg inSet
    exact False.elim (incompatible ok t p x inj pos seen)

end Erdos132.ShortStarCover
#print axioms Erdos132.ShortStarCover.incompatible
#print axioms Erdos132.ShortStarCover.heavy_realized_four
