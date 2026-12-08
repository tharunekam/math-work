import factory

/-! A fixed-target refinement of Jean-Félix M.'s parameter choice.
The level argument and geometric estimates come from Factory's Erdős 132 proof,
with the quantitative layer comparison from the pinned PowerRate proof. -/

namespace Erdos132W50.Cutoff
open Erdos132 Erdos132.New Finset
open scoped Classical

def cutoff (t k : ℕ) := bigN k (16*758^3) (96^3) + (3+2*t^2)

/-- The internal size parameter may be chosen separately for each requested
rare-distance count using the exact layer-density inequality. -/
theorem complex_level (t k : ℕ) (hk : 2 ≤ k) (tk : t ≤ k)
    (budget : 4*(t*(4*t-3)+1) ≤ alphaInv k) (X : Finset ℂ)
    (size : cutoff t k ≤ X.card) : t ≤ (rare X).card := by
  change bigN k (16*758^3) (96^3) + (3+2*t^2) ≤ X.card at size
  let p : Par := ⟨k,16*758^3,96^3⟩
  have ok : p.Ok := ⟨hk,by norm_num [p],by norm_num [p]⟩
  have large : p.N₀ ≤ X.card := (Nat.le_add_right (bigN _ _ _) _).trans size
  by_contra small
  obtain ⟨i,_,layerSize⟩ := first_step_explicit t X (labels_of_card (by omega)) (Nat.lt_of_not_ge small)
  let Y := peel X i
  obtain ⟨j,v,l,inLayer,layerCover,chain⟩ := Chain.l103 Y
  obtain ⟨cards,_,_,counts⟩ := Chain.d5 j X
  have few : (rare X).card ≤ p.R := by
    change (rare X).card ≤ k-1
    omega
  have situation : Sit p (rot j X) := ⟨Constants.kf p ok, Constants.sf p _ ok (cards ▸ large),
    counts ▸ few, TwoBridge.circleBound _ _, conicBound, twoCirclesBound⟩
  have sites : SeqIn (rot j X) (fun a => Complex.I ^ j * v a) l :=
    ⟨chain,fun a ha => mem_image_of_mem _ (peel_subset X i (FirstStep.mem_layer.1 (inLayer a ha)).1)⟩
  have length : X.card < alphaInv k * l := calc
    X.card < (t*(4*t-3)+1) * (layer Y).card := layerSize
    _ ≤ (t*(4*t-3)+1) * (4*l) := Nat.mul_le_mul_left _ layerCover
    _ = (4*(t*(4*t-3)+1))*l := by ring
    _ ≤ alphaInv k * l := Nat.mul_le_mul_right l budget
  have lengthReal : p.α * X.card < l := by
    rw [Par.α,one_div,inv_mul_lt_iff₀ (by exact_mod_cast Constants.alphaInv_pos ok.1)]
    exact_mod_cast length
  obtain ⟨o,w,L,center⟩ := centre p _ situation _ l sites (cards ▸ lengthReal)
  obtain ⟨S,b,scaleData⟩ := scale p _ situation o w L center
  exact ScaleTwo.p146 p situation.K TwoBridge.lemmaO_shift o w S b scaleData

/-- For t=2 the required coefficient is 44, while alphaInv 3 equals 60. -/
theorem two_rare_above_cutoff (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (size : cutoff 2 3 ≤ A.card) : 2 ≤ (OMA.S_erdos_132.rareDistances A).card :=
  (TwoBridge.level_statement_iff 2 (cutoff 2 3)).mp
    (complex_level 2 3 (by decide) (by decide) (by decide)) A size

end Erdos132W50.Cutoff

#print axioms Erdos132W50.Cutoff.two_rare_above_cutoff
