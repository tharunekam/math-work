import DoublingSteps

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace A154258.AxisDoubling

theorem local_one {R : Type*} [CommRing R] (n : ℕ)
    (trace : 2*fibR R (n+2)=fibR R (n+1)) :
    2*fibR R n = -fibR R (n+1) ∧ 2*fibR R (n+2)=fibR R (n+1) := by
  constructor
  · linear_combination trace - 2 * fibR_step R n
  · exact trace

theorem local_two {R : Type*} [CommRing R] (n : ℕ)
    (trace : 2*fibR R (n+3)=fibR R (n+2)) :
    2*fibR R n = 3*fibR R (n+2) ∧ 2*fibR R (n+4)=3*fibR R (n+2) := by
  have e0 := fibR_step R n
  have e1 := fibR_step R (n+1)
  have e2 := fibR_step R (n+2)
  constructor
  · linear_combination -2*e0 - trace + 2*e1
  · linear_combination 2*e2 + trace

theorem square_of_scaled {R : Type*} [CommRing R] {z u a : R}
    (row : 2*z=a*u) : 4*z^2=a^2*u^2 := by
  linear_combination (2*z+a*u)*row

theorem crossed_square_zero {R : Type*} [Field R] {m z c b u : R}
    (unit20 : (20:R)≠0) (norm : 5*u^2=(-4:R))
    (choice : 5*m^2=-(5*c+b^2)) (row : 4*z^2=b^2*u^2) :
    m^2+c-z^2=0 := by
  apply (mul_eq_zero.mp (show (20:R)*(m^2+c-z^2)=0 by
    linear_combination 4*choice - b^2*norm - 5*row)).resolve_left unit20

theorem square_lifts_at {R : Type*} [Field R] (k r t : ℕ) (large : r < k)
    (m c b : R) (anti : ∀ s, fibR R (s+2*k) = -fibR R s)
    (norm : 5*(fibR R k)^2=(-4:R)) (unit20 : (20:R)≠0)
    (choice : 5*m^2=-(5*c+b^2))
    (left : 4*(fibR R (k-r))^2=b^2*(fibR R k)^2)
    (right : 4*(fibR R (k+r))^2=b^2*(fibR R k)^2)
    (old : t%k=r ∨ t%k=k-r) :
    t%(2*k)=r ∨ t%(2*k)=2*k-r ∨ m^2+c-(fibR R t)^2=0 := by
  have per := square_half_period (2*k) anti t
  have options := two_lifts t k (by omega)
  by_cases lo : t%(2*k)=r
  · exact Or.inl lo
  by_cases hi : t%(2*k)=2*k-r
  · exact Or.inr (Or.inl hi)
  right; right
  have bad : t%(2*k)=k-r ∨ t%(2*k)=k+r := by omega
  rcases bad with bad|bad
  · rw [bad] at per
    rw [per]
    exact crossed_square_zero unit20 norm choice left
  · rw [bad] at per
    rw [per]
    exact crossed_square_zero unit20 norm choice right

theorem square_one_doubling {R : Type*} [Field R] (k t : ℕ) (large : 1 < k)
    (m : R) (anti : ∀ s, fibR R (s+2*k) = -fibR R s)
    (trace : 2*fibR R (k+1)=fibR R k) (norm : 5*(fibR R k)^2=(-4:R))
    (unit20 : (20:R)≠0) (choice : 5*m^2=(-6:R))
    (old : t%k=1 ∨ t%k=k-1) :
    t%(2*k)=1 ∨ t%(2*k)=2*k-1 ∨ m^2+1-(fibR R t)^2=0 := by
  have eq₁ : k-1+1=k := by omega
  have eq₂ : k-1+2=k+1 := by omega
  have near := local_one (R:=R) (k-1) (by simpa only [eq₁,eq₂] using trace)
  rw [eq₁,eq₂] at near
  apply square_lifts_at k 1 t large m 1 1 anti norm unit20 (by convert choice using 1 <;> ring) _ _ old
  · have hn : 2*fibR R (k-1)=(-1:R)*fibR R k := by simpa using near.1
    simpa using square_of_scaled hn
  · have hp : 2*fibR R (k+1)=(1:R)*fibR R k := by simpa using near.2
    exact square_of_scaled hp

theorem square_two_doubling {R : Type*} [Field R] (k t : ℕ) (large : 2 < k)
    (m : R) (anti : ∀ s, fibR R (s+2*k) = -fibR R s)
    (trace : 2*fibR R (k+1)=fibR R k) (norm : 5*(fibR R k)^2=(-4:R))
    (unit20 : (20:R)≠0) (choice : 5*m^2=(-14:R))
    (old : t%k=2 ∨ t%k=k-2) :
    t%(2*k)=2 ∨ t%(2*k)=2*k-2 ∨ m^2+1-(fibR R t)^2=0 := by
  have eq₂ : k-2+2=k := by omega
  have eq₃ : k-2+3=k+1 := by omega
  have eq₄ : k-2+4=k+2 := by omega
  have near := local_two (R:=R) (k-2) (by simpa only [eq₂,eq₃] using trace)
  rw [eq₂,eq₄] at near
  exact square_lifts_at k 2 t large m 1 3 anti norm unit20 (by convert choice using 1 <;> ring)
    (square_of_scaled near.1) (square_of_scaled near.2) old

#print axioms square_one_doubling
#print axioms square_two_doubling
end A154258.AxisDoubling
