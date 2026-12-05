import PellTransport
import SquareInputs

namespace SixInputs.PellTransport

theorem positiveScale (t : Int) (ht : 0 ≤ t) : 0 < scale t := by
  dsimp [scale,largest]
  have h := Int.mul_nonneg ht ht
  have h' := Int.mul_nonneg h ht
  grind

theorem squareProgressionIff (t z : Int) (ht : 0 ≤ t) :
    (∃ y : Int, value 1 (middle t) (largest t) (t+scale t*z) = y^2) ↔
    (∃ w : Int, value (largest t-middle t) (largest t-1) (largest t) z = w^2) := by
  constructor
  · rintro ⟨y,hy⟩
    rw [valueTransport] at hy
    let k := scale t
    have hk : 0 < k := positiveScale t ht
    have kc : (k.toNat : Int) = k := Int.toNat_of_nonneg (by omega)
    have pos : 0 < k.toNat := by omega
    obtain ⟨n,hn⟩ : ∃ n : Nat, (n:Int)^2=y^2 := by
      by_cases h : 0 ≤ y
      · exact ⟨y.toNat, by rw [Int.toNat_of_nonneg h]⟩
      · refine ⟨(-y).toNat, ?_⟩
        rw [Int.toNat_of_nonneg (by omega)]
        grind only
    apply SixInputs.PolynomialFour.integer_root k.toNat n pos
    rw [kc, hn]
    exact hy.symm
  · rintro ⟨y,hy⟩
    exact ⟨scale t*y,squareTransport t z y hy⟩

#print axioms squareProgressionIff
end SixInputs.PellTransport
