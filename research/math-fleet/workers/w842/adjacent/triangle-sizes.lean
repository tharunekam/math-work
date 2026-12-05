import Std

namespace TriangleStrip

private theorem six_error {p N g : Nat} (hp : 3 ≤ p) (hn : 1 ≤ N)
    (large : 4*p^2*(N+1) ≤ g) (threshold : 145 ≤ g) :
    6*(p*(N+5)) < g := by
  by_cases big : 5 ≤ p
  · have floor := Nat.mul_le_mul_right (N+1) (show 20 ≤ 4*p by omega)
    have small : 6*(N+5) < 4*p*(N+1) := by omega
    have scaled := Nat.mul_lt_mul_of_pos_left small (show 0 < p by omega)
    have l : p*(6*(N+5)) = 6*(p*(N+5)) := by grind
    have r : p*(4*p*(N+1)) = 4*p^2*(N+1) := by grind
    omega
  · have cases : p=3 ∨ p=4 := by omega
    rcases cases with rfl | rfl
    · change 36*(N+1) ≤ g at large
      omega
    · change 64*(N+1) ≤ g at large
      omega

theorem triangle_sizes {c m g p N d b L e : Nat} (hp : 3 ≤ p)
    (large : 4*p^2*(N+1) ≤ g) (threshold : 145 ≤ g) (hd : d < p*N)
    (gap : g = c-m) (ct : c = p*b+d+1) (bt : b = 3*L+e)
    (he : e ≤ 5) (strip : 2*c ≤ 5*m) :
    d ≤ L ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  have hn : 1 ≤ N := by
    by_cases zero : N=0
    · simp [zero] at hd
    · omega
  let T := p*e+d+1
  have form : c=3*(p*L)+T := by rw [ct,bt]; dsimp [T]; grind
  have tbound : T ≤ p*(N+5) := by
    have ee := Nat.mul_le_mul_left p he
    dsimp [T]
    rw [Nat.mul_add]
    omega
  have triple := Nat.mul_le_mul_right (N+1) hp
  have et := Nat.mul_le_mul_left p (show N+5 ≤ p*(N+1) by omega)
  have nd := Nat.mul_le_mul_left p (show N ≤ N+1 by omega)
  have dd := Nat.mul_le_mul_left (3*p) (show d ≤ p*(N+1) by omega)
  have scale : (3*p)*(p*(N+1))+p*(p*(N+1)) = 4*p^2*(N+1) := by grind
  have gc : g ≤ c := by rw [gap]; exact Nat.sub_le _ _
  have csplit : c = m+g := by omega
  have dc : (3*p)*d+T ≤ c := by omega
  have first : d ≤ L := by
    by_cases ok : d ≤ L
    · exact ok
    · have too := Nat.mul_lt_mul_of_pos_left (show L < d by omega) (show 0 < 3*p by omega)
      have normalize : (3*p)*L = 3*(p*L) := by grind
      omega
  have six := six_error hp hn large threshold
  have small := Nat.mul_le_mul_left 6 tbound
  have gbound : g < 2*(p*L) := by omega
  have expanded : p*(L+e)+d+1 = p*L+T := by dsimp [T]; grind
  have last : p*(L+e)+d+1 < m := by omega
  have classBound := Nat.mul_le_mul_right (L+e) hp
  exact ⟨first,by omega,last⟩

theorem sharp_counterexample :
    let p := 3; let N := 3; let d := 8; let e := 5; let L := 24
    let b := 77; let c := 240; let m := 96; let g := 144
    3 ≤ p ∧ 4*p^2*(N+1) ≤ g ∧ d<p*N ∧ g=c-m ∧ c=p*b+d+1 ∧
    b=3*L+e ∧ e≤5 ∧ 2*m<c ∧ 2*c≤5*m ∧ ¬(p*(L+e)+d+1<m) := by decide

theorem large_prime_cut {p N g : Nat} (hp : 29 ≤ p) (large : 4*p^2*(N+1) ≤ g) : 145 ≤ g := by
  have square : 29*29 ≤ p^2 := by
    simpa only [Nat.pow_two] using Nat.mul_le_mul hp hp
  have grow : 4*p^2*(N+1) = 4*p^2*N+4*p^2 := by grind
  omega

#print axioms triangle_sizes
#print axioms sharp_counterexample
#print axioms large_prime_cut
end TriangleStrip
