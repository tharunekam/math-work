import ThreeSpokeNineNormalized

namespace Erdos132.ThreeSpokeSixSlots
open Finset Erdos132.PlanarGram Erdos132.ThreeSpokeProfiles
open OMA.S_erdos_132

private theorem mem_rare (A : Finset Plane) (d : ℝ) (one : 1≤pairMultiplicity A d)
    (few : pairMultiplicity A d≤A.card) : d∈rareDistances A := by
  classical
  let E := A.offDiag.filter (fun p=>dist p.1 p.2=d)
  have hp : 0<E.card := by
    change 1≤E.card/2 at one
    omega
  obtain ⟨p,he⟩ := card_pos.mp hp
  obtain ⟨mem,eq⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_image.mpr ⟨p,mem,eq⟩,one,few⟩

private theorem three_from (A : Finset Plane) (d e f : ℝ) (de : d<e) (ef : e<f)
    (hd : 1≤pairMultiplicity A d ∧ pairMultiplicity A d≤A.card)
    (he : 1≤pairMultiplicity A e ∧ pairMultiplicity A e≤A.card)
    (hf : 1≤pairMultiplicity A f ∧ pairMultiplicity A f≤A.card) : 3≤(rareDistances A).card :=
  two_lt_card_iff.mpr ⟨d,e,f,mem_rare A d hd.1 hd.2,mem_rare A e he.1 he.2,
    mem_rare A f hf.1 hf.2,de.ne,(de.trans ef).ne,ef.ne⟩

/-- For a local nine-site configuration covered by one of the four exact
frequency rows, at least three distinct distances are canonically rare. -/
theorem three_rare_of_histogram (A : Finset Plane) (size : 9≤A.card) (q : Bool)
    (cert : (levels q++[1,3]).map (fun z=>pairMultiplicity A (Real.sqrt z))∈publishedRows q) :
    3≤(rareDistances A).card := by
  let lo := Real.sqrt ((2-Real.sqrt 3)/2)
  let hi := Real.sqrt ((2+Real.sqrt 3)/2)
  have root := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  have square := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have lowpositive : (0:ℝ)≤(2-Real.sqrt 3)/2 := by nlinarith [sq_nonneg (Real.sqrt 3-2)]
  have ll : lo<1 := by
    have gap : (2-Real.sqrt 3)/2 < 1 := by linarith
    simpa only [lo,Real.sqrt_one] using Real.sqrt_lt_sqrt lowpositive gap
  have hh : 1<hi := by
    have gap : (1:ℝ)<(2+Real.sqrt 3)/2 := by linarith
    simpa only [hi,Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) gap
  have rl : Real.sqrt ((3:ℝ)/4)<1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3:ℝ)/4<1)
  have rh : (1:ℝ)<Real.sqrt ((7:ℝ)/4) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<7/4)
  cases q with
  | false =>
    change [pairMultiplicity A (Real.sqrt (1/4)),pairMultiplicity A (Real.sqrt (3/4)),
      pairMultiplicity A (Real.sqrt (7/4)),pairMultiplicity A (Real.sqrt 1),
      pairMultiplicity A (Real.sqrt 3)]∈[[16,9,4,7,0],[15,9,6,6,0],[14,8,8,5,1]] at cert
    simp only [Real.sqrt_one,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,
      and_true,eq_self] at cert
    apply three_from A _ _ _ rl rh <;> rcases cert with h|h|h <;> obtain ⟨h0,h1,h2,h3,h4⟩ := h <;> omega
  | true =>
    change [pairMultiplicity A lo,pairMultiplicity A (Real.sqrt (1/2)),pairMultiplicity A hi,
      pairMultiplicity A (Real.sqrt 1),pairMultiplicity A (Real.sqrt 3)]∈[[6,18,6,6,0]] at cert
    simp only [Real.sqrt_one,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,
      and_true,eq_self] at cert
    obtain ⟨h0,h1,h2,h3,h4⟩ := cert
    apply three_from A _ _ _ ll hh <;> omega

#print axioms three_rare_of_histogram
end Erdos132.ThreeSpokeSixSlots
