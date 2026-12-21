import SmallSquareDivisor

/-! A complete two-family test for the first denominator in Sierpiński's equation.
For each prime p > 5 the least first denominator has the form a*b*h with
coprime positive a and b. The residual divisor splits into two possibilities. -/

namespace SierpinskiSingleDivisor

/-- Reducing the ratio d/x to lowest terms eliminates the square-divisor search. -/
theorem reduced_square_divisor {r x : ℕ} (hx : 0 < x) (hc : r.Coprime x) (c : ℕ) :
    (∃ d : ℕ, d ∣ x^2 ∧ r ∣ c*x+d) ↔
    ∃ a b h : ℕ, a.Coprime b ∧ x=a*b*h ∧ r ∣ a+c*b := by
  constructor
  · rintro ⟨d,⟨m,hm⟩,hr⟩
    let g := d.gcd x
    have hg : 0<g := Nat.gcd_pos_of_pos_right _ hx
    obtain ⟨a,b,cop,da,xb⟩ := Nat.exists_coprime d x
    change d=a*g at da
    change x=b*g at xb
    have divides : a ∣ b^2*g := by
      refine ⟨m,Nat.eq_of_mul_eq_mul_left hg ?_⟩
      calc
        g*(b^2*g) = (b*g)^2 := by ring
        _ = x^2 := by rw [xb]
        _ = d*m := hm
        _ = g*(a*m) := by rw [da]; ring
    obtain ⟨h,gh⟩ := (cop.pow_right 2).dvd_of_dvd_mul_left divides
    have cg : r.Coprime g := Nat.Coprime.of_dvd_right ⟨b,xb.trans (Nat.mul_comm _ _)⟩ hc
    refine ⟨a,b,h,cop,?_,cg.dvd_of_dvd_mul_left ?_⟩
    · calc
        x = b*g := xb
        _ = a*b*h := by rw [gh]; ring
    · have eqn : g*(a+c*b) = c*x+d := by rw [xb,da]; ring
      rwa [eqn]
  · rintro ⟨a,b,h,_,xh,hr⟩
    refine ⟨a^2*h, ⟨b^2*h,by rw [xh]; ring⟩, ?_⟩
    have eqn : c*x+a^2*h = (a*h)*(a+c*b) := by rw [xh]; ring
    rw [eqn]
    exact dvd_mul_of_dvd_right hr _

/-- For r=5abh-p, a+p*b and a*(1+5*b^2*h) are congruent modulo r.
The cancellation is legitimate because the remainder is coprime to x. -/
theorem shifted_weight_iff {p r a b h : ℕ} (eqn : p+r=5*(a*b*h))
    (ca : r.Coprime a) : r ∣ a+p*b ↔ r ∣ 1+5*b^2*h := by
  have shift : a+p*b+r*b = a*(1+5*b^2*h) := by
    calc
      a+p*b+r*b = a+(p+r)*b := by ring
      _ = a*(1+5*b^2*h) := by rw [eqn]; ring
  have tail : r ∣ r*b := ⟨b,rfl⟩
  constructor
  · intro H
    apply ca.dvd_of_dvd_mul_left
    rw [←shift]
    exact dvd_add H tail
  · intro H
    have both : r ∣ a+p*b+r*b := by
      rw [shift]
      exact dvd_mul_of_dvd_right H _
    exact (Nat.dvd_add_iff_left tail).mpr both

/-- This characterizes all primes greater than five having three unit fractions.
The two divisor tests depend only on the positive factorization x=a*b*h. -/
theorem coprime_two_family_criterion {p : ℕ} (hp : p.Prime) (hp5 : 5<p) :
    Solution p ↔ ∃ a b h r : ℕ, 0<a ∧ 0<b ∧ 0<h ∧ 0<r ∧ a.Coprime b ∧
      p+r=5*(a*b*h) ∧ r≤2*p ∧ (r ∣ a+b ∨ r ∣ 1+5*b^2*h) := by
  rw [square_of_first_denominator hp hp5]
  constructor
  · rintro ⟨x,d,lo,hi,hd,hres⟩
    let r := 5*x-p
    have off : p+r=5*x := by dsimp [r]; omega
    have rp : 0<r := Nat.sub_pos_of_lt lo
    have hx : 0<x := by omega
    have cx : r.Coprime x := Nat.Coprime.of_dvd_right
      (show x ∣ p*x from ⟨p,Nat.mul_comm p x⟩) (coprime_remainder hp hp5 lo hi)
    have classified : ∃ a b h : ℕ, a.Coprime b ∧ x=a*b*h ∧ (r ∣ a+b ∨ r ∣ a+p*b) := by
      rcases hres with HA | HB
      · have one : r ∣ 1*x+d := by simpa using HA
        obtain ⟨a,b,h,c,eq,res⟩ := (reduced_square_divisor hx cx 1).mp ⟨d,hd,one⟩
        exact ⟨a,b,h,c,eq,Or.inl (by simpa using res)⟩
      · obtain ⟨a,b,h,c,eq,res⟩ := (reduced_square_divisor hx cx p).mp ⟨d,hd,HB⟩
        exact ⟨a,b,h,c,eq,Or.inr res⟩
    obtain ⟨a,b,h,c,xh,res⟩ := classified
    have pos : 0<a*b*h := xh ▸ hx
    have ab := Nat.pos_of_mul_pos_right pos
    have ca : r.Coprime a := Nat.Coprime.of_dvd_right
      (show a ∣ x from ⟨b*h,by rw [xh,Nat.mul_assoc]⟩) cx
    have eqn : p+r=5*(a*b*h) := off.trans (congrArg (fun n : ℕ => 5*n) xh)
    refine ⟨a,b,h,r,Nat.pos_of_mul_pos_right ab,Nat.pos_of_mul_pos_left ab,
      Nat.pos_of_mul_pos_left pos,rp,c,eqn,by omega,?_⟩
    exact res.imp id (shifted_weight_iff eqn ca).mp
  · rintro ⟨a,b,h,r,ha,hb,hh,hr,c,off,bound,res⟩
    let x := a*b*h
    have hx : 0<x := Nat.mul_pos (Nat.mul_pos ha hb) hh
    change p+r=5*x at off
    have lo : p<5*x := by omega
    have hi : 5*x≤3*p := by omega
    have rem : 5*x-p=r := by omega
    have cx : r.Coprime x := rem ▸ Nat.Coprime.of_dvd_right
      (show x ∣ p*x from ⟨p,Nat.mul_comm p x⟩) (coprime_remainder hp hp5 lo hi)
    have ca : r.Coprime a := Nat.Coprime.of_dvd_right
      (show a ∣ x from ⟨b*h,Nat.mul_assoc _ _ _⟩) cx
    rcases res with simple | shifted
    · obtain ⟨d,hd,test⟩ := (reduced_square_divisor hx cx 1).mpr
        ⟨a,b,h,c,rfl,by simpa using simple⟩
      exact ⟨x,d,lo,hi,hd,Or.inl (by simpa only [rem,Nat.one_mul] using test)⟩
    · have test := (shifted_weight_iff (a:=a) (b:=b) (h:=h) off ca).mpr shifted
      obtain ⟨d,hd,div⟩ := (reduced_square_divisor hx cx p).mpr ⟨a,b,h,c,rfl,test⟩
      exact ⟨x,d,lo,hi,hd,Or.inr (by simpa only [rem] using div)⟩

end SierpinskiSingleDivisor

#print axioms SierpinskiSingleDivisor.reduced_square_divisor
#print axioms SierpinskiSingleDivisor.shifted_weight_iff
#print axioms SierpinskiSingleDivisor.coprime_two_family_criterion
