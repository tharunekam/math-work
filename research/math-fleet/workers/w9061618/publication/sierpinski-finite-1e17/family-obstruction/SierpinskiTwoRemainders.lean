import SierpinskiFamilyObstruction

/-! Exact two-remainder criterion and the first four gaps after the stock window. -/

namespace SierpinskiTwoRemainders

/-- Multiplication by a residue with an explicit inverse preserves cancellation. -/
private theorem cancel_unit {m a b c v : Nat} (unit : Nat.ModEq m (c*v) 1)
    (same : Nat.ModEq m (a*c) (b*c)) : Nat.ModEq m a b := by
  calc
    a ≡ a*1 [MOD m] := by rw [Nat.mul_one]
    _ ≡ a*(c*v) [MOD m] := unit.symm.mul_left a
    _ ≡ b*(c*v) [MOD m] := by simpa only [Nat.mul_assoc] using same.mul_right v
    _ ≡ b*1 [MOD m] := unit.mul_left b
    _ ≡ b [MOD m] := by rw [Nat.mul_one]

/-- Given the least residues of −p and its inverse, just two divisibility tests suffice. -/
theorem two_remainder_test {p a d r s : Nat} (ha : 0<a) (hd : 0<d)
    (r_small : r<5*a*d) (s_small : s<5*a*d) (root : 5*a*d ∣ p+r)
    (inverse : Nat.ModEq (5*a*d) (r*s) 1) :
    (∃ f : Nat, f ∣ 5*a^2*d+1 ∧ 5*a*d ∣ p+f) ↔
      r ∣ 5*a^2*d+1 ∨ s ∣ 5*a^2*d+1 := by
  let w := a*d
  let m := 5*a*d
  let n := 5*a^2*d+1
  change (∃ f : Nat, f ∣ n ∧ m ∣ p+f) ↔ r ∣ n ∨ s ∣ n
  have identity : n=a*m+1 := by dsimp [n,m]; ring
  have one : Nat.ModEq m n 1 := by
    change n%m=1%m
    rw [identity, Nat.mul_add_mod_self_right]
  have small_product : n < m*m := by
    have wa : a ≤ w := by simpa [w] using Nat.mul_le_mul_left a (show 1≤d by omega)
    have ww : 0 < w*w := Nat.mul_pos (Nat.mul_pos ha hd) (Nat.mul_pos ha hd)
    have aw := Nat.mul_le_mul_right w wa
    have coeff : m=5*w := by dsimp [m,w]; ring
    rw [identity,coeff]
    nlinarith only [ww,aw]
  have equal_small {x y : Nat} (h : Nat.ModEq m x y) (hx : x < m) (hy : y < m) : x=y := by
    change x%m=y%m at h
    simpa only [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using h
  constructor
  · rintro ⟨f, ⟨g, productEq⟩, hit⟩
    have rf : Nat.ModEq m f r :=
      Nat.ModEq.add_left_cancel' p (hit.modEq_zero_nat.trans root.modEq_zero_nat.symm)
    have fg : Nat.ModEq m (f*g) 1 := productEq ▸ one
    have rg : Nat.ModEq m (r*g) 1 := (rf.symm.mul_right g).trans fg
    have gs : Nat.ModEq m g s := by
      apply cancel_unit inverse
      simpa only [Nat.mul_comm g r, Nat.mul_comm s r] using rg.trans inverse.symm
    by_cases small : f < m
    · have eqn := equal_small rf small r_small
      exact Or.inl (eqn ▸ (show f ∣ n from ⟨g,productEq⟩))
    · have smaller : g < m := by
        by_contra! large
        have bound := Nat.mul_le_mul (Nat.le_of_not_gt small) large
        omega
      have eqn := equal_small gs smaller s_small
      exact Or.inr (eqn ▸ (show g ∣ n from ⟨f,by rw [productEq,Nat.mul_comm]⟩))
  · rintro (left | right)
    · exact ⟨r,left,root⟩
    · obtain ⟨f,productEq⟩ := right
      have fs : Nat.ModEq m (s*f) 1 := productEq ▸ one
      have fr : Nat.ModEq m f r := by
        apply cancel_unit (show Nat.ModEq m (s*r) 1 by simpa only [Nat.mul_comm s r] using inverse)
        simpa only [Nat.mul_comm f s] using fs.trans inverse.symm
      refine ⟨f,⟨s,by rw [productEq,Nat.mul_comm]⟩,?_⟩
      exact ((fr.add_left p).dvd_iff (dvd_refl _)).mpr root

/-- No valid Type I triple simultaneously covers the four new stock gaps. -/
theorem no_single_extension {a d f : Nat} (ha : 0<a) (hd : 0<d) (factor : f ∣ 5*a^2*d+1)
    (h1 : 5*a*d ∣ 100058457671172001+f) (h2 : 5*a*d ∣ 100716754615167601+f)
    (h3 : 5*a*d ∣ 100753329495218401+f) (h4 : 5*a*d ∣ 100836265283699401+f) : False := by
  let m := 5*a*d
  have sub (x y : Nat) (l : m ∣ x+f) (r : m ∣ y+f) : m ∣ x-y := by
    have both := Nat.dvd_sub l r
    rwa [show x+f-(y+f)=x-y by omega] at both
  have d2 := sub _ _ h2 h1
  have d3 := sub _ _ h3 h1
  have d4 := sub _ _ h4 h1
  have period : m ∣ 2784600 := Nat.dvd_gcd (Nat.dvd_gcd d2 d3) d4
  have first : Nat.ModEq 2784600 100058457671172001 1 := by decide +kernel
  exact SierpinskiFamilyObstruction.unit_obstruction ha hd factor
    ((((first.of_dvd period).add_right f).dvd_iff (dvd_refl _)).mp h1)

def fits (p : Nat) (t : Nat × Nat × Nat) : Bool :=
  decide (0<t.1 ∧ 0<t.2.1 ∧ 0<t.2.2 ∧ t.2.2 ∣ 5*t.1^2*t.2.1+1 ∧
    5*t.1*t.2.1 ∣ p+t.2.2)

theorem two_cover_four : ([100058457671172001,100716754615167601,100753329495218401,
    100836265283699401] : List Nat).all (fun p => [(426,5,149),(50,5719,51099)].any (fits p)) = true := by
  decide +kernel

#print axioms two_remainder_test
#print axioms no_single_extension
#print axioms two_cover_four

end SierpinskiTwoRemainders
