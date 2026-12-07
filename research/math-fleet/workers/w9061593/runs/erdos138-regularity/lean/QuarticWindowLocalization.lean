import QuarticFrequencyCorners
import RegisteredDerivativeFamilies

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate
open Classical

/-- Localizing the physical variable before squaring its Fourier
coefficient costs nothing after averaging the translate. The fourth
pair of endpoints can therefore be taken from the same short window. -/
theorem translated_window_second_moment {G I : Type*} [AddCommGroup G] [Fintype G]
    [Fintype I] [Nonempty I] (F : G → ℂ) (z : I → G) :
    Complex.normSq (𝔼 x:G, F x) ≤ 𝔼 t:G, Complex.normSq (𝔼 i:I, F (t+z i)) := by
  let H (t : G) := 𝔼 i:I, F (t+z i)
  have eq : (𝔼 t:G, H t)=𝔼 x:G, F x := by
    dsimp only [H]
    rw [Finset.expect_comm]
    have shift (i : I) : (𝔼 t:G, F (t+z i))=𝔼 x:G, F x :=
      Fintype.expect_equiv (Equiv.addRight (z i)) _ _ (fun _ => rfl)
    simp only [shift,Fintype.expect_const]
  have cs := (pow_le_pow_left₀ (norm_nonneg _) (complex_norm_expect_le H) 2).trans
    (real_expect_square (fun t => ‖H t‖))
  simpa only [← eq,Complex.normSq_eq_norm_sq,H] using cs

/-- Source-coordinate location of each of the physical vertices, after
writing every derivative direction as a difference of interval endpoints.
Its progression translate depends on the vertex and the three original
starts only. It does not depend on the endpoint choices. -/
set_option maxHeartbeats 400000 in
theorem recenter_quartic_vertex {R : Type*} [CommRing R] (j : Fin 16)
    (base q b₁ b₂ b₃ : R) (l r : Fin 4 → R) :
    (base+q*(∑ i,l i))+quarticCornerShift
      (b₁+q*(r 0-l 0)) (b₂+q*(r 1-l 1)) (b₃+q*(r 2-l 2)) (q*(r 3-l 3)) j.val =
      base+quarticCornerShift b₁ b₂ b₃ 0 j.val+
        q*(∑ i : Fin 4, if j.val.testBit i.val then r i else l i) := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,quarticCornerShift,Nat.testBit] <;> ring

/-- All sixteen recentered vertex arguments belong to copies of a
single progression with the same width. The bound is sharp for the
largest endpoint sum and remains valid before embedding into a new prime. -/
theorem quartic_endpoint_support (L : ℕ) (positive : 0<L)
    (l r : Fin 4 → Fin (2*L)) (j : Fin 16) :
    (∑ i : Fin 4, if j.val.testBit i.val then (r i).val else (l i).val)≤8*L-4 := by
  have each (i : Fin 4) :
      (if j.val.testBit i.val then (r i).val else (l i).val)≤2*L-1 := by
    split
    · have := (r i).isLt; omega
    · have := (l i).isLt; omega
  have s := sum_le_sum (s:=univ) (fun i _ => each i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  omega

end E138Regularity.Higher
