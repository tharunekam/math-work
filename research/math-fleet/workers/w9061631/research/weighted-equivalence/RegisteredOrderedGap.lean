import OrderedPrimeDenominators
import ShortConductorTable
import RatioAnchorPrime

/-! Sharp ratio for all registered Sierpinski mask inputs. No finite upper
cutoff or nonexistence hypothesis enters this statement. -/
namespace SierpinskiRegisteredRatio

theorem masked_gap {p x y z : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (xy : x≤y) (yz : y≤z) (miss : ¬p∣y)
    (eqn : 5*x*y*z=p*(y*z+x*z+x*y)) (base : p%278460=1)
    (passed : SierpinskiShortRatios.masks.all (fun e => e.2.testBit (p%e.1))=true) :
    125*p*y≤(p+14)*z := by
  obtain ⟨t,k,u,F,ht,hk,hu,hf,ez,ek,total,fu,square,cap⟩ :=
    SierpinskiOrderedEgyptian.conductor_parameters hp p5 hx xy yz miss eqn
  have coeff : 125*x≤k*(p+14) := by
    by_cases small : k<110
    · obtain ⟨ekn,offset⟩ := SierpinskiShortRatios.classified_of_arithmetic
        hk hu hf small total fu square base passed
      subst k
      rcases offset with e|e <;> omega
    · have huge : 144≤p := by omega
      let v := k-25
      have kv : k=v+25 := by dsimp [v]; omega
      have floor : 85≤v := by dsimp [v]; omega
      have prod := Nat.mul_le_mul_left v huge
      rw [kv] at cap ⊢
      nlinarith only [cap,floor,prod]
  have scaled : x*(125*p*y)≤x*((p+14)*z) := by
    calc
      x*(125*p*y) = (125*x)*(p*y) := by ring
      _ ≤ (k*(p+14))*(p*y) := Nat.mul_le_mul_right (p*y) coeff
      _ = (p+14)*p*(y*k) := by ring
      _ = x*((p+14)*z) := by rw [←ek,ez]; ring
  exact Nat.le_of_mul_le_mul_left scaled hx

theorem equality_example :
    ∃ p x y z : ℕ, p.Prime ∧ 5<p ∧ 0<x ∧ x≤y ∧ y≤z ∧ ¬p∣y ∧
      5*x*y*z=p*(y*z+x*z+x*y) ∧ p%278460=1 ∧
      SierpinskiShortRatios.masks.all (fun e => e.2.testBit (p%e.1))=true ∧
      125*p*y=(p+14)*z := by
  refine ⟨2882403784261,576480756855,119638822688104425859914,14954852835940416657125870,
    SierpinskiRatioPrime.anchor_prime,?_⟩
  decide +kernel

#print axioms masked_gap
#print axioms equality_example
end SierpinskiRegisteredRatio
