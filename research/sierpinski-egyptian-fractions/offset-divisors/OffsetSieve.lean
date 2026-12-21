import Mathlib

namespace Sierpinski.OffsetSieve

def Witness (p : ℕ) : Prop :=
  ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ, a ∣ x ∧ b ∣ x ∧
    ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

/-- The local implication underlying the arbitrary-power logarithmic sieve. -/
theorem of_offset_prime_divisor {p m q : ℕ}
    (h5 : 5 ∣ p+m) (hm : 0<m) (hcap : m ≤ 2*p)
    (hc : q.Coprime 5) (hq : q ∣ p+m) (hminus : m ∣ q+1) :
    Witness p := by
  obtain ⟨x,hx⟩ := h5
  have hqx : q ∣ x := hc.dvd_of_dvd_mul_left (hx ▸ hq)
  have hoff : 5*x-p=m := by omega
  exact ⟨x,by omega,by omega,q,1,hqx,one_dvd _,Or.inl (by simpa only [hoff] using hminus)⟩

theorem avoids_local_class {p m q : ℕ} (hne : ¬ Witness p)
    (hp : p%5=1) (hr : m%5=4) (hm : 0<m) (hcap : m ≤ 2*p)
    (hc : q.Coprime 5) (hminus : m ∣ q+1) : ¬ q ∣ p+m := by
  intro hd
  apply hne
  apply of_offset_prime_divisor (m := m) (q := q) _ hm hcap hc hd hminus
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- A fixed divisor r>1 can be paired with a larger prime. Both divisors
are incomparable, and the constructed witness uses the unweighted alternative. -/
theorem incomparable_offset {p m r q : ℕ} (hr : 1<r)
    (hqr : r<q) (hpq : q.Prime) (h5r : 5*r ∣ p+m)
    (hm : 0<m) (hcap : m≤2*p) (hc : q.Coprime 5)
    (hq : q ∣ p+m) (hminus : m ∣ q+r) :
    ∃ x a b : ℕ, p<5*x ∧ 5*x≤3*p ∧ a∣x ∧ b∣x ∧
      (5*x-p)∣a+b ∧ ¬a∣b ∧ ¬b∣a := by
  obtain ⟨y,hy⟩ := h5r
  let x := r*y
  have hx : p+m=5*x := by dsimp [x]; simpa only [Nat.mul_assoc] using hy
  have hd : q ∣ x := hc.dvd_of_dvd_mul_left (hx ▸ hq)
  have hrd : r ∣ x := ⟨y,rfl⟩
  have hlarge : ¬q ∣ r := fun h => (Nat.not_le_of_lt hqr) (Nat.le_of_dvd (by omega) h)
  have hsmall : ¬r ∣ q := by
    intro h
    rcases (Nat.dvd_prime hpq).mp h with h1 | heq <;> omega
  have hs : 5*x-p=m := by omega
  exact ⟨x,q,r,by omega,by omega,hd,hrd,by simpa only [hs] using hminus,hlarge,hsmall⟩

/-- The unary q+1 certificate is already forbidden by the registered nested
hypothesis. This describes precisely the overlap used in the analytic note. -/
theorem unary_overlaps_nested {p m q x : ℕ} (hp : 0<p) (hm : 0<m) (heq : p+m=5*x)
    (hx : q ∣ x) (hq : m ∣ q+1) :
    ∃ s d : ℕ, 0<s ∧ 0<d ∧ d ∣ s*p+1 ∧ 5*s ∣ d+1 := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨s,hs⟩ := hq
  have hspos : 0<s := by by_contra h; have : s=0 := by omega; simp [this] at hs
  have hkpos : 0<k := by by_contra h; have : k=0 := by omega; simp [this] at hk; omega
  have hpos : 0 < 5*s*k := by positivity
  have hdeq : 5*s*k-1+1=5*s*k := by omega
  have hrec : s*p+1=q*(5*s*k-1) := by
    have ht : s*(p+m)=s*(5*(q*k)) := by rw [heq,hk]
    calc
      s*p+1 = s*p+(q+1)-q := by omega
      _ = s*(p+m)-q := by rw [hs]; simp only [Nat.mul_add]; rw [Nat.mul_comm m s]
      _ = s*(5*(q*k))-q := by rw [ht]
      _ = q*(5*s*k)-q := by congr 1 <;> ring
      _ = q*(5*s*k-1) := by rw [Nat.mul_sub, Nat.mul_one]
  refine ⟨s,5*s*k-1,hspos,?_,⟨q,?_⟩,⟨k,hdeq⟩⟩
  · have hsk : 1≤s*k := Nat.succ_le_of_lt (Nat.mul_pos hspos hkpos)
    have h5 : 5*s*k=5*(s*k) := Nat.mul_assoc _ _ _
    omega
  · simpa only [Nat.mul_comm] using hrec

end Sierpinski.OffsetSieve
