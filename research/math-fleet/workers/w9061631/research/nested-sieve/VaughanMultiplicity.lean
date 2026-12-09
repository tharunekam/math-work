import VaughanWeighted

/-! Ordered Egyptian triples and spacing of Vaughan's first denominators. -/
namespace SierpinskiVaughan

/-- Each modulus puts its positive offset in a narrow rational interval. -/
theorem offset_interval {n q r s t k S : ℕ} (hr : 0<r) (hq : 0<q)
    (shape : q+1=5*r*s*t) (value : q*k=r*n+s) (small : s≤S) :
    n≤q*(5*(s*t*k)-n) ∧ q*(5*(s*t*k)-n)≤n+2*S*q := by
  rw [offset_formula hr shape value]
  have sr : s≤r*S := small.trans (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right S hr)
  have h := Nat.mul_le_mul_left (5*s*t) sr
  have qs : (q+1)*S≤(2*q)*S :=
    Nat.mul_le_mul_right S (by omega)
  constructor
  · omega
  · calc
      n+5*s^2*t ≤ n+(q+1)*S := by rw [shape]; nlinarith only [h]
      _ ≤ n+2*S*q := by nlinarith only [qs]

/-- Distinct increasing moduli produce strictly decreasing offsets
whenever the interval error is smaller than the separation. -/
theorem separated_offsets {n q Q d D S : ℕ} (increasing : q<Q)
    (lower : n≤q*d) (upper : Q*D≤n+2*S*Q) (size : 2*S*q*Q<n) :
    D<d := by
  by_contra! h
  have a := Nat.mul_le_mul_left Q lower
  have b := Nat.mul_le_mul_left q upper
  have c := Nat.mul_le_mul_left (q*Q) h
  have e := Nat.mul_le_mul_right n (Nat.succ_le_of_lt increasing)
  nlinarith only [a,b,c,e,size]

/-- In the high range the two divisors in the explicit construction differ. -/
theorem ordered_parameters {n q r s k S : ℕ} (hr : 0<r)
    (value : q*k=r*n+s) (small : s≤S) (large : q*S<n) : s<k := by
  have rn : n≤r*n := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right n hr
  have qs := Nat.mul_le_mul_left q small
  by_contra! h
  have qk := Nat.mul_le_mul_left q h
  omega

/-- A Vaughan certificate yields an ordered triple. The displayed polynomial
equality is precisely the equality 5/n = 1/x + 1/y + 1/z after multiplying
by the positive product n*x*y*z. -/
theorem ordered_egyptian {n r s t k : ℕ} (hr : 0<r) (hs : 0<s)
    (ht : 0<t) (sk : s<k) (identity : 5*r*s*t*k=r*n+s+k) :
    let x := s*t*k
    let y := n*r*s*t
    let z := n*r*t*k
    0<x ∧ x<y ∧ y<z ∧ n≤y ∧
      5*x*y*z=n*(y*z+x*z+x*y) := by
  dsimp only
  have hk : 0<k := hs.trans sk
  have hx : 0<s*t*k := Nat.mul_pos (Nat.mul_pos hs ht) hk
  obtain ⟨_,hu,_,_,_⟩ := explicit_weight hr hs ht hk identity
  have kx : k ≤ s*t*k := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right k (Nat.mul_pos hs ht)
  have kn : k<n := by omega
  have hn : 0<n := hk.trans kn
  have nr : n≤n*r := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hr
  have xy : s*t*k<n*r*s*t := calc
    s*t*k < (s*t)*(n*r) := Nat.mul_lt_mul_of_pos_left (kn.trans_le nr) (Nat.mul_pos hs ht)
    _ = _ := by ring
  have yz : n*r*s*t<n*r*t*k := calc
    n*r*s*t = (n*r*t)*s := by ring
    _ < (n*r*t)*k := Nat.mul_lt_mul_of_pos_left sk (Nat.mul_pos (Nat.mul_pos hn hr) ht)
    _ = _ := by ring
  have ny : n≤n*r*s*t := by
    calc
      n ≤ n*(r*s*t) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (Nat.mul_pos (Nat.mul_pos hr hs) ht)
      _ = _ := by ring
  refine ⟨hx,xy,yz,ny,?_⟩
  calc
    5*(s*t*k)*(n*r*s*t)*(n*r*t*k) =
        (5*r*s*t*k)*(n^2*r*s*t^2*k) := by ring
    _ = (r*n+s+k)*(n^2*r*s*t^2*k) := by rw [identity]
    _ = _ := by ring

end SierpinskiVaughan
