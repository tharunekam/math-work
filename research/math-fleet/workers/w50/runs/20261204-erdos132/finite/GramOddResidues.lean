import GramSpecialization

namespace Erdos132.GramOddResidues

open Erdos132.IndependentDistanceClique (gram)
open Erdos132.PlanarGram (Plane sqDist)

/-- Translating each argument by a multiple of four changes the doubled
Gram determinant from 4 t³ by a multiple of eight. The first derivative
of the Gram determinant at the constant tuple is 2 t² in each slot. -/
theorem four_shift (t a b c d e f : ℤ) : ∃ w : ℤ,
    gram (t+4*a) (t+4*b) (t+4*c) (t+4*d) (t+4*e) (t+4*f) = 4*t^3+8*w := by
  let s := a+b+c+d+e+f
  let cubic := gram a b c d e f
  let quadratic := gram (1+a) (1+b) (1+c) (1+d) (1+e) (1+f) - cubic - 4 - 2*s
  refine ⟨t^2*s+2*t*quadratic+8*cubic,?_⟩
  dsimp [quadratic,cubic,s,gram]
  ring

theorem obstruction (u a b c d e f : ℤ) :
    gram (2*u+1+4*a) (2*u+1+4*b) (2*u+1+4*c) (2*u+1+4*d)
      (2*u+1+4*e) (2*u+1+4*f) ≠ 0 := by
  obtain ⟨w,eq⟩ := four_shift (2*u+1) a b c d e f
  have shift : 4*(2*u+1)^3 = 8*(4*u^3+6*u^2+3*u)+4 := by ring
  rw [shift] at eq
  omega

/-- No four planar sites have all six squared lengths in a common scaled
odd residue modulo four. The realizing coordinates may be arbitrary reals. -/
theorem no_four (scale : ℝ) (hs : scale ≠ 0) (u : ℤ) (p q r s : Plane)
    (cover : ∀ d ∈ [sqDist p q,sqDist p r,sqDist p s,sqDist q r,sqDist q s,sqDist r s],
      ∃ k : ℤ, d=scale*((2*u+1+4*k : ℤ):ℝ)) : False := by
  obtain ⟨a,ha⟩ := cover (sqDist p q) (by simp)
  obtain ⟨b,hb⟩ := cover (sqDist p r) (by simp)
  obtain ⟨c,hc⟩ := cover (sqDist p s) (by simp)
  obtain ⟨d,hd⟩ := cover (sqDist q r) (by simp)
  obtain ⟨e,he⟩ := cover (sqDist q s) (by simp)
  obtain ⟨f,hf⟩ := cover (sqDist r s) (by simp)
  have geo : gram (sqDist p q) (sqDist p r) (sqDist p s)
      (sqDist q r) (sqDist q s) (sqDist r s) = 0 := PlanarGram.gram_eq_zero p q r s
  rw [ha,hb,hc,hd,he,hf] at geo
  have sc (a b c d e f : ℝ) : gram (scale*a) (scale*b) (scale*c)
      (scale*d) (scale*e) (scale*f) = scale^3*gram a b c d e f := by unfold gram; ring
  rw [sc] at geo
  have zero := (mul_eq_zero.mp geo).resolve_left (pow_ne_zero _ hs)
  apply obstruction u a b c d e f
  unfold gram at zero ⊢
  exact_mod_cast zero

theorem clique_card_le_three (scale : ℝ) (hs : scale ≠ 0) (u : ℤ) (B : Finset Plane)
    (all : ∀ x∈B, ∀ y∈B, x≠y → ∃ k : ℤ, sqDist x y=scale*((2*u+1+4*k:ℤ):ℝ)) :
    B.card ≤ 3 := by
  classical
  by_contra! large
  obtain ⟨S,sub,four⟩ := Finset.exists_subset_card_eq (show 4≤B.card by omega)
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,shape⟩ := Finset.card_eq_four.mp four
  have ha : a∈B := sub (by simp [shape])
  have hb : b∈B := sub (by simp [shape])
  have hc : c∈B := sub (by simp [shape])
  have hd : d∈B := sub (by simp [shape])
  apply no_four scale hs u a b c d
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact all a ha b hb ab
  · exact all a ha c hc ac
  · exact all a ha d hd ad
  · exact all b hb c hc bc
  · exact all b hb d hd bd
  · exact all c hc d hd cd

end Erdos132.GramOddResidues
#print axioms Erdos132.GramOddResidues.four_shift
#print axioms Erdos132.GramOddResidues.obstruction
#print axioms Erdos132.GramOddResidues.no_four
#print axioms Erdos132.GramOddResidues.clique_card_le_three
