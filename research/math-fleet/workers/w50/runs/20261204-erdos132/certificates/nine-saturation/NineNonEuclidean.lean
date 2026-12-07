import NineRationalSpectra01
import NineIntegralGram248
import NineIntegralGram354
import NineIntegralGram371
import NinePencilSpectra20
import NineIntegralGram567

namespace Erdos132.NineNonEuclidean
open Erdos132.NineRhombus (Site Realizes)
open Erdos132.NineGramPencil (positive)
open Erdos132.RhombusPolarization (Plane)

theorem impossible24 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8a44a82050610c900960a240240 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) : False := by
  have p0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have p1 : 0 < v 1 := positive real (i := 0) (j := 3) (by decide)
  have all := Erdos132.NineRationalSpectra01.pattern024 f v real
  have bad := all (1 : Fin 6)
  change ((1:ℤ):ℝ)*v 1=((-1:ℤ):ℝ)*v 0 at bad
  norm_num at bad
  linarith

theorem impossible248 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x80801066050042b32225451b448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) : False := by
  have p0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  obtain ⟨_,_,_,_,bad⟩ := Erdos132.NineIntegralGram248.spectrum f v real distinct
  nlinarith [sq_nonneg (2*v 1-v 0),sq_pos_of_pos p0]

theorem impossible354 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xa38290182d40ca0218cc0d1488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) : False := by
  have p0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  obtain ⟨_,_,_,_,bad⟩ := Erdos132.NineIntegralGram354.spectrum f v real distinct
  nlinarith [sq_nonneg (2*v 1+v 0),sq_pos_of_pos p0]

theorem impossible371 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xd440d0024506630c328c40b488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) : False := by
  have p0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  obtain ⟨_,_,_,_,bad⟩ := Erdos132.NineIntegralGram371.spectrum f v real distinct
  nlinarith [sq_nonneg (2*v 1+v 0),sq_pos_of_pos p0]

theorem impossible479 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x88000170348302985c45991a688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) : False := by
  obtain ⟨t,_,_,_,_,_,bad⟩ := Erdos132.NinePencilSpectra20.pattern479 f v real distinct
  nlinarith [sq_nonneg (t-2)]

theorem impossible567 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x48aad3a6461441c11c40a814688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) : False := by
  have p0 : 0 < v 0 := positive real (i := 0) (j := 1) (by decide)
  have p5 : 0 < v 5 := positive real (i := 4) (j := 6) (by decide)
  obtain ⟨_,_,_,_,bad⟩ := Erdos132.NineIntegralGram567.spectrum f v real distinct
  linarith

end Erdos132.NineNonEuclidean
#print axioms Erdos132.NineNonEuclidean.impossible24
#print axioms Erdos132.NineNonEuclidean.impossible248
#print axioms Erdos132.NineNonEuclidean.impossible354
#print axioms Erdos132.NineNonEuclidean.impossible371
#print axioms Erdos132.NineNonEuclidean.impossible479
#print axioms Erdos132.NineNonEuclidean.impossible567
