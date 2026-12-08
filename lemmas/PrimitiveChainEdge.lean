import lemmas.PrimitiveOrderStep
import lemmas.PrimitiveBinaryNorm

/-!
# A divisibility edge for a shifted second exponent

The target congruence and the unit factors transfer divisibility between
the power difference and the unrestricted binary norm. An anisotropic
modulus cannot occur to exact odd order in that norm.
-/

namespace PrimitiveSelector

private theorem cancelResidue {a b m : Nat} (h : (a+b)%m = a%m) : m ∣ b := by
  obtain ⟨i,j,heq⟩ := Nat.mod_eq_mod_iff.mp h
  have zero : b%m = 0%m := Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
  exact Nat.dvd_of_mod_eq_zero (by simpa using zero)

private theorem cancelWeightedSum {m a b v w : Nat} (ha : m.Coprime a)
    (hb : m.Coprime b) (hs : m ∣ a*v+b*w) : m ∣ v ↔ m ∣ w := by
  constructor
  · intro hv
    have hv' : m ∣ a*v := Nat.dvd_trans hv (Nat.dvd_mul_left _ _)
    exact hb.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right hv').mpr hs)
  · intro hw
    have hw' : m ∣ b*w := Nat.dvd_trans hw (Nat.dvd_mul_left _ _)
    exact ha.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left hw').mpr hs)

/-- A target congruence modulo a power of q transfers divisibility at
every divisor power between the binary norm and the power difference. -/
theorem transferShiftedNorm {q m j R c d h x y : Nat}
    (units : q.Coprime (4*25)) (level : q^j ∣ m)
    (target : 25^h * R % m = 4^c % m)
    (repr : R = 4^c * 25^d + x^2 + y^2) :
    q^j ∣ 25^(d+h)-1 ↔ q^j ∣ x^2+y^2 := by
  let T := 25^(d+h)
  have ht : 0 < T := Nat.pow_pos (by decide)
  have id : 25^h * R =
      4^c + (4^c*(T-1) + 25^h*(x^2+y^2)) := by
    calc
      25^h * R = 4^c * T + 25^h * (x^2+y^2) := by
        dsimp [T]
        rw [repr, Nat.pow_add, Nat.add_assoc, Nat.mul_add]
        ac_rfl
      _ = 4^c + (4^c*(T-1) + 25^h*(x^2+y^2)) := by
        have pred : 1+(T-1) = T := by omega
        conv => lhs; rw [← pred]
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  rw [id] at target
  have weighted := Nat.dvd_trans level (cancelResidue target)
  obtain ⟨four,twentyFive⟩ := Nat.coprime_mul_iff_right.mp units
  exact cancelWeightedSum ((four.pow_left j).pow_right c)
    ((twentyFive.pow_left j).pow_right h) weighted

/-- A valid chain edge forces q to divide the quotient of the shifted
exponent by p. Consequently p*q divides that exponent, even when p and
q have a common factor. -/
theorem shiftedExponentEdge {q p k u h R c d x y : Nat}
    (hq : 1 < q) (hp : 0 < p) (units : q.Coprime (4*25))
    (anisotropic : ∀ a b : Nat, q ∣ a^2+b^2 → q ∣ a ∧ q ∣ b)
    (unit : q.gcd u = 1)
    (base : 25^p % q^(2*k+2) = (1+q^(2*k+1)*u) % q^(2*k+2))
    (target : 25^h * R % q^(2*k+2) = 4^c % q^(2*k+2))
    (repr : R = 4^c * 25^d + x^2 + y^2) (old : p ∣ d+h) :
    p*q ∣ d+h := by
  have quotient : q ∣ (d+h)/p := by
    apply Decidable.byContradiction
    intro missing
    have step := shiftedOrderStep (s:=2*k+1) hq (by omega) hp base unit old missing
    have nested : q^(2*k+1) ∣ q^(2*k+2) := by
      show q^(2*k+1) ∣ q^((2*k+1)+1)
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_right _ _
    have norm := (transferShiftedNorm units nested target repr).mp step.1
    have more := binaryNormEvenStep hq anisotropic k x y norm
    exact step.2 ((transferShiftedNorm units (Nat.dvd_refl _) target repr).mpr more)
  obtain ⟨t, ht⟩ := old
  rw [ht, Nat.mul_div_cancel_left _ hp] at quotient
  obtain ⟨v, hv⟩ := quotient
  exact ⟨v, by rw [ht, hv, Nat.mul_assoc]⟩

#print axioms transferShiftedNorm
#print axioms shiftedExponentEdge

end PrimitiveSelector
