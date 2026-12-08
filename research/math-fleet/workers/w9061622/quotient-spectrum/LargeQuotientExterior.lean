module

public import QuotientCutoffs

public section

namespace Erdos552.QuotientSpectrum

/-- Starting at z=5k+1, the squared exterior obstruction is positive all
the way to 12k+9. Here q=2k and the exterior size is z+t. -/
private theorem exterior_interval (k t : Int) (hk : 36 ≤ k) (ht : 0 ≤ t)
    (top : t ≤ 7*k+8)
    (threshold : 0 < 2*(2*k)^4-139*(2*k)^3-100*(2*k)^2+12*(2*k)+16) :
    let s := 5*k+1+t
    s^2*(4*s-3) < ((4*k+1)*s-4*(2*k+1)^2)^2 := by
  dsimp only
  let z := 5*k + 1
  let b := k-36
  have hb : 0 ≤ b := by omega
  have bb := Int.mul_nonneg hb hb
  have bbb := Int.mul_nonneg bb hb
  have lin : 0 ≤ 32*k^3-348*k^2-128*k-12 := by
    have eq : 32*k^3-348*k^2-128*k-12 = 32*(b*b*b)+3108*(b*b)+99232*b+1037364 := by
      dsimp [b]; grind only
    omega
  have quad : 0 ≤ 16*k^2-52*k-8-4*t := by
    have eq : 16*k^2-52*k-8-4*(7*k+8) = 16*(b*b)+1072*b+17816 := by
      dsimp [b]; grind only
    omega
  have l := Int.mul_nonneg ht lin
  have u := Int.mul_nonneg (Int.mul_nonneg ht ht) quad
  have base : 2*(((4*k+1)*z-4*(2*k+1)^2)^2-z^2*(4*z-3)) =
      2*(2*k)^4-139*(2*k)^3-100*(2*k)^2+12*(2*k)+16 := by dsimp [z]; grind only
  have delta : ((4*k+1)*(z+t)-4*(2*k+1)^2)^2-(z+t)^2*(4*(z+t)-3) =
      (((4*k+1)*z-4*(2*k+1)^2)^2-z^2*(4*z-3)) +
      t*(32*k^3-348*k^2-128*k-12) + (t*t)*(16*k^2-52*k-8-4*t) := by
    dsimp [z]; grind only
  change (z+t)^2*(4*(z+t)-3) < ((4*k+1)*(z+t)-4*(2*k+1)^2)^2
  omega

/-- The exterior matching and C4-free inequalities give a linear exterior
bound in every even quotient degree at least 72. -/
theorem large_exterior_bound (q s : Nat) (hq : 72 ≤ q) (even : q%2=0)
    (upper : s ≤ 6*q+9)
    (exterior : (2*(q+1)*(s-2*q-2)-s)^2 ≤ s^2*(4*s-3)) : s ≤ 5*(q/2) := by
  let k := q/2
  have eq : q = 2*k := by omega
  by_cases done : s ≤ 5*k
  · exact done
  · have su : 2*q ≤ s := by omega
    have suu : 2 ≤ s-2*q := by omega
    have h5 : 5 ≤ s-2*q-2 := by omega
    have mult := Nat.mul_le_mul_left (2*(q+1)) h5
    have enough : s ≤ 2*(q+1)*(s-2*q-2) := by omega
    have ss : 3 ≤ 4*s := by omega
    have raw := Int.ofNat_le.mpr exterior
    simp only [Int.natCast_pow, Int.natCast_mul, Int.natCast_add, Int.ofNat_sub enough,
      Int.ofNat_sub suu, Int.ofNat_sub su, Int.ofNat_sub ss] at raw
    let K := (k : Int)
    let S := (s : Int)
    have qK : (q : Int) = 2*K := by omega
    have hK : 36 ≤ K := by omega
    have step := Int.ofNat_lt.mpr (exterior_quartic_cutoff hq)
    simp only [Int.natCast_pow, Int.natCast_mul, Int.natCast_add] at step
    have pos : 0 < 2*(2*K)^4-139*(2*K)^3-100*(2*K)^2+12*(2*K)+16 := by rw [← qK]; omega
    let t := S-(5*K+1)
    have ext := exterior_interval K t hK (by omega) (by omega) pos
    have yz : 5*K+1+t = S := by omega
    dsimp only at ext
    rw [yz] at ext
    have id : 2*((q:Int)+1)*(S-2*(q:Int)-2)-S = (4*K+1)*S-4*(2*K+1)^2 := by rw [qK]; grind only
    change (2*((q:Int)+1)*(S-2*(q:Int)-2)-S)^2 ≤ S^2*(4*S-3) at raw
    rw [id] at raw
    omega

end Erdos552.QuotientSpectrum

#print axioms Erdos552.QuotientSpectrum.large_exterior_bound
