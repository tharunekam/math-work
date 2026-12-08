import AxisDoubling

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling

/-- Each residue modulo d has two lifts when the modulus doubles. -/
theorem two_lifts (n d : ℕ) (pos : 0 < d) :
    n%(2*d)=n%d ∨ n%(2*d)=n%d+d := by
  let z := n%(2*d)
  have bz : z < 2*d := Nat.mod_lt _ (by omega)
  have reduce : z%d=n%d := by
    dsimp [z]
    exact Nat.mod_mod_of_dvd n (show d∣2*d from ⟨2,by omega⟩)
  by_cases h : z < d
  · left
    simpa only [Nat.mod_eq_of_lt h] using reduce
  · right
    have t : z-d < d := by omega
    have w : (z-d)%d=z-d := Nat.mod_eq_of_lt t
    have eqn : z%d=(z-d)%d := by
      calc
        z%d=((z-d)+d)%d := congrArg (fun v : ℕ => v%d) (by omega)
        _ = (z-d)%d := Nat.add_mod_right _ _
    change z=n%d+d
    omega

theorem ordinary_doubling {R : Type*} [CommRing R]
    (L s : ℕ) (large : 3 < L) (m : R)
    (h0 : fibR R L=0) (h1 : fibR R (L+1)=(-1:R)) (choice : m^2=(-4:R))
    (old : s%L=3 ∨ s%L=L-3) :
    s%(2*L)=3 ∨ s%(2*L)=2*L-3 ∨ m^2+2-fibR R s=0 := by
  have hm : L-3+3=L := by omega
  have hm1 : L-3+4=L+1 := by omega
  have near := local_ordinary (R:=R) (L-3) (by simpa only [hm] using h0)
    (by simpa only [hm1] using h1)
  have next : L-3+6=L+3 := by omega
  rw [next] at near
  have anti := shift_neg L h0 h1
  have per := one_full_period L anti s
  have options := two_lifts s L (by omega)
  by_cases first : s%(2*L)=3
  · exact Or.inl first
  by_cases last : s%(2*L)=2*L-3
  · exact Or.inr (Or.inl last)
  right; right
  have bad : s%(2*L)=L-3 ∨ s%(2*L)=L+3 := by omega
  rcases bad with bad|bad
  · rw [bad,near.1] at per
    rw [choice,per]
    ring
  · rw [bad,near.2] at per
    rw [choice,per]
    ring

theorem square_doubling {R : Type*} [Field R]
    (k t : ℕ) (large : 4 < k) (m : R)
    (h0 : fibR R (2*k)=0) (h1 : fibR R (2*k+1)=(-1:R))
    (trace : 2*fibR R (k+1)=fibR R k) (norm : 5*(fibR R k)^2=(-4:R))
    (unit20 : (20:R)≠0) (choice : 5*m^2=(-94:R))
    (old : t%k=4 ∨ t%k=k-4) :
    t%(2*k)=4 ∨ t%(2*k)=2*k-4 ∨ m^2+9-(fibR R t)^2=0 := by
  have hm : k-4+4=k := by omega
  have hm1 : k-4+5=k+1 := by omega
  have near := local_square (R:=R) (k-4) (by simpa only [hm,hm1] using trace)
  have next : k-4+8=k+4 := by omega
  rw [hm,next] at near
  have anti := shift_neg (2*k) h0 h1
  have per := square_half_period (2*k) anti t
  have options := two_lifts t k (by omega)
  by_cases first : t%(2*k)=4
  · exact Or.inl first
  by_cases last : t%(2*k)=2*k-4
  · exact Or.inr (Or.inl last)
  right; right
  have bad : t%(2*k)=k-4 ∨ t%(2*k)=k+4 := by omega
  rcases bad with bad|bad
  · rw [bad] at per
    rw [per]
    exact squared_value unit20 norm near.1 choice
  · rw [bad] at per
    rw [per]
    exact squared_value unit20 norm near.2 choice

#print axioms two_lifts
#print axioms ordinary_doubling
#print axioms square_doubling
end A154258.AxisDoubling
