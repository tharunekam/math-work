import VaughanNormalForms

/-! Replace two divisors of a fixed first denominator by a single divisor of
its square. The least possible complementary factor for a square divisor
retains the full common divisor of the input and the first denominator. -/

namespace SierpinskiSquareDivisors

def atDenominator (x f L : ℕ) : Prop :=
  ∃ a b : ℕ, a∣x ∧ b∣x ∧ f∣a+L*b

/-- All factorizations D=c*b with c,b|x have D/gcd(D,x) dividing c. This
least possible c is attained by b=gcd(D,x) whenever D divides x squared. -/
theorem least_complement {D x : ℕ} (hx : 0<x) (dd : D∣x^2) :
    D/D.gcd x ∣ x ∧
    ∀ {c b : ℕ}, D=c*b → b∣x → D/D.gcd x∣c := by
  let G := D.gcd x
  let C := D/G
  let U := x/G
  have hG : 0<G := Nat.gcd_pos_of_pos_right D hx
  have ed : C*G=D := Nat.div_mul_cancel (Nat.gcd_dvd_left D x)
  have ex : U*G=x := Nat.div_mul_cancel (Nat.gcd_dvd_right D x)
  have cop : C.Coprime U := Nat.coprime_div_gcd_div_gcd hG
  constructor
  · change C∣x
    apply cop.dvd_of_dvd_mul_right (m:=x)
    apply (Nat.mul_dvd_mul_iff_right hG).mp
    simpa only [ed,Nat.mul_assoc,ex,pow_two] using dd
  · intro c b eqn bx
    have bd : b∣D := ⟨c,by rw [eqn]; ring⟩
    have bg : b∣G := Nat.dvd_gcd bd bx
    have hb : 0<b := Nat.pos_of_dvd_of_pos bx hx
    obtain ⟨k,ek⟩ := bg
    change C∣c
    refine ⟨k,?_⟩
    apply Nat.eq_of_mul_eq_mul_right hb
    calc
      c*b = D := eqn.symm
      _ = C*G := ed.symm
      _ = C*k*b := by rw [ek]; ring

theorem at_iff_single_divisor {x f L : ℕ} (hx : 0<x) :
    atDenominator x f L ↔ ∃ D : ℕ, D∣x^2 ∧ f*(D/D.gcd x)∣x+L*D := by
  constructor
  · rintro ⟨a,b,da,db,fit⟩
    obtain ⟨c,ec⟩ := da
    have cx : c∣x := ⟨a,by rw [ec]; ring⟩
    let D := c*b
    have dx : D∣x^2 := by simpa only [pow_two,D] using Nat.mul_dvd_mul cx db
    refine ⟨D,dx,?_⟩
    have cut : D/D.gcd x∣c := (least_complement hx dx).2 (c:=c) (b:=b) rfl db
    apply (Nat.mul_dvd_mul_left f cut).trans
    have sum : (a+L*b)*c=x+L*D := by dsimp [D]; rw [ec]; ring
    simpa only [←sum] using Nat.mul_dvd_mul_right c fit
  · rintro ⟨D,dx,hit⟩
    let G := D.gcd x
    let C := D/G
    have hx2 : 0<x^2 := by positivity
    have dp := Nat.pos_of_dvd_of_pos dx hx2
    have ed : C*G=D := Nat.div_mul_cancel (Nat.gcd_dvd_left D x)
    have cp : 0<C := Nat.pos_of_dvd_of_pos ⟨G,ed.symm⟩ dp
    obtain ⟨a,ea⟩ := (least_complement hx dx).1
    change x=C*a at ea
    refine ⟨a,G,⟨C,by rw [ea]; ring⟩,Nat.gcd_dvd_right D x,?_⟩
    apply (Nat.mul_dvd_mul_iff_right cp).mp
    have sum : (a+L*G)*C=x+L*D := by rw [ea,←ed]; ring
    simpa only [sum] using hit

/-- All ordered divisor pairs determining a given square divisor are exactly
the common contractions of the one maximal pair, including every possible
common nonunit scale. -/
theorem ratio_fiber {x D a b : ℕ} (hx : 0<x) (dd : D∣x^2) :
    (a∣x ∧ b∣x ∧ D*a=x*b) ↔ ∃ t : ℕ, 0<t ∧
      x/(D/D.gcd x)=a*t ∧ D.gcd x=b*t := by
  let G := D.gcd x
  let C := D/G
  let A := x/C
  have ed : C*G=D := Nat.div_mul_cancel (Nat.gcd_dvd_left D x)
  have cx : C∣x := (least_complement hx dd).1
  have cp : 0<C := Nat.pos_of_dvd_of_pos cx hx
  have ex : A*C=x := Nat.div_mul_cancel cx
  constructor
  · rintro ⟨da,db,ratio⟩
    have ap := Nat.pos_of_dvd_of_pos da hx
    obtain ⟨c,ec⟩ := da
    have dc : D=c*b := by
      apply Nat.eq_of_mul_eq_mul_right ap
      calc
        D*a=x*b := ratio
        _ = (c*b)*a := by rw [ec]; ring
    obtain ⟨t,et⟩ := (least_complement hx dd).2 dc db
    change c=C*t at et
    have ct : 0<c := Nat.pos_of_dvd_of_pos ⟨a,by rw [ec]; ring⟩ hx
    have tp : 0<t := Nat.pos_of_dvd_of_pos ⟨C,by rw [et]; ring⟩ ct
    refine ⟨t,tp,?_,?_⟩
    · change A=a*t
      apply Nat.eq_of_mul_eq_mul_right cp
      calc
        A*C=x := ex
        _ = (a*t)*C := by rw [ec,et]; ring
    · change G=b*t
      apply Nat.mul_left_cancel cp
      calc
        C*G=D := ed
        _ = C*(b*t) := by rw [dc,et]; ring
  · rintro ⟨t,_,ea,eb⟩
    change A=a*t at ea
    change G=b*t at eb
    have da : a∣A := ⟨t,ea⟩
    have db : b∣G := ⟨t,eb⟩
    refine ⟨da.trans ⟨C,ex.symm⟩,db.trans (Nat.gcd_dvd_right D x),?_⟩
    calc
      D*a = (C*(b*t))*a := by rw [←ed,eb]
      _ = ((a*t)*C)*b := by ring
      _ = x*b := by rw [←ea,ex]

/-- The modulus records exactly which contractions within a ratio fiber give
a weighted witness. -/
theorem weighted_ratio_fiber {x D a b f L : ℕ} (hx : 0<x) (dd : D∣x^2) :
    (a∣x ∧ b∣x ∧ D*a=x*b ∧ f∣a+L*b) ↔ ∃ t : ℕ, 0<t ∧
      x/(D/D.gcd x)=a*t ∧ D.gcd x=b*t ∧ f*t∣x/(D/D.gcd x)+L*D.gcd x := by
  constructor
  · rintro ⟨da,db,eqn,hit⟩
    obtain ⟨t,ht,ea,eb⟩ := (ratio_fiber hx dd).mp ⟨da,db,eqn⟩
    refine ⟨t,ht,ea,eb,?_⟩
    have sum : x/(D/D.gcd x)+L*D.gcd x=(a+L*b)*t := by rw [ea,eb]; ring
    simpa only [sum] using Nat.mul_dvd_mul_right t hit
  · rintro ⟨t,ht,ea,eb,hit⟩
    obtain ⟨da,db,eqn⟩ := (ratio_fiber hx dd).mpr ⟨t,ht,ea,eb⟩
    refine ⟨da,db,eqn,(Nat.mul_dvd_mul_iff_right ht).mp ?_⟩
    have sum : x/(D/D.gcd x)+L*D.gcd x=(a+L*b)*t := by rw [ea,eb]; ring
    simpa only [sum] using hit

/-- If f and x are coprime, the extra cofactor in the modulus cancels. -/
theorem primitive_iff_residue {x f L : ℕ} (hx : 0<x) (cop : f.Coprime x) :
    atDenominator x f L ↔ ∃ D : ℕ, D∣x^2 ∧ f∣x+L*D := by
  constructor
  · intro h
    obtain ⟨D,dx,hit⟩ := (at_iff_single_divisor hx).mp h
    exact ⟨D,dx,(dvd_mul_right f (D/D.gcd x)).trans hit⟩
  · rintro ⟨D,dx,hit⟩
    let G := D.gcd x
    let C := D/G
    have cx : C∣x := (least_complement hx dx).1
    have cd : C∣D := ⟨G,(Nat.div_mul_cancel (Nat.gcd_dvd_left D x)).symm⟩
    have fc : f.Coprime C := Nat.Coprime.coprime_dvd_right cx cop
    apply (at_iff_single_divisor hx).mpr
    exact ⟨D,dx,fc.mul_dvd_of_dvd_of_dvd hit (dvd_add cx (dvd_mul_of_dvd_right cd L))⟩

theorem coprime_offset {x n : ℕ} (lo : n<5*x) (cop : x.Coprime n) : (5*x-n).Coprime x := by
  let f := 5*x-n
  let g := f.gcd x
  have df : g∣f := Nat.gcd_dvd_left f x
  have dx : g∣x := Nat.gcd_dvd_right f x
  have rec : 5*x-f=n := by dsimp [f]; omega
  have dn : g∣n := by
    simpa only [rec] using Nat.dvd_sub (dx.trans (show x∣5*x from ⟨5,by ring⟩)) df
  have one : g∣1 := by simpa only [cop.gcd_eq_one] using Nat.dvd_gcd dx dn
  exact Nat.eq_one_of_dvd_one one

/-- At a primitive first denominator, the first weighted branch is a
square-divisor residue with target -x. -/
theorem first_at_iff {x n : ℕ} (lo : n<5*x) (cop : x.Coprime n) :
    atDenominator x (5*x-n) 1 ↔ ∃ D : ℕ, D∣x^2 ∧ 5*x-n∣x+D := by
  simpa only [Nat.one_mul] using
    (primitive_iff_residue (L:=1) (by omega : 0<x) (coprime_offset lo cop))

/-- At a primitive first denominator, the second target is the unique class
solving 5D+1=0 modulo the offset whenever 5 is invertible. No division by
five is required in the theorem. -/
theorem second_at_iff {x n : ℕ} (lo : n<5*x) (cop : x.Coprime n) :
    atDenominator x (5*x-n) n ↔ ∃ D : ℕ, D∣x^2 ∧ 5*x-n∣1+5*D := by
  let f := 5*x-n
  have fc := coprime_offset lo cop
  have eqn : n+f=5*x := by dsimp [f]; omega
  have identity (D : ℕ) : x+n*D+f*D=x*(1+5*D) := by
    calc
      x+n*D+f*D = x+(n+f)*D := by ring
      _ = x*(1+5*D) := by rw [eqn]; ring
  rw [primitive_iff_residue (by omega : 0<x) fc]
  constructor
  · rintro ⟨D,dx,hit⟩
    refine ⟨D,dx,fc.dvd_of_dvd_mul_left ?_⟩
    change f∣x*(1+5*D)
    rw [←identity]
    exact dvd_add hit (dvd_mul_right f D)
  · rintro ⟨D,dx,hit⟩
    refine ⟨D,dx,?_⟩
    change f∣x+n*D
    apply (Nat.dvd_add_iff_left (dvd_mul_right f D)).mpr
    rw [identity]
    exact dvd_mul_of_dvd_right hit x

/-- On arbitrary inputs the second coefficient has an exact canonical scale.
No coprimality is required. -/
theorem second_all_at_iff {x n : ℕ} (lo : n<5*x) :
    atDenominator x (5*x-n) n ↔ ∃ D : ℕ, D∣x^2 ∧
      5*x-n∣(x/(D/D.gcd x))*(1+5*D) := by
  let f := 5*x-n
  have hx : 0<x := by omega
  have nf : n+f=5*x := by dsimp [f]; omega
  rw [at_iff_single_divisor hx]
  apply exists_congr
  intro D
  apply and_congr_right
  intro dx
  let C := D/D.gcd x
  let G := D.gcd x
  have dip := Nat.pos_of_dvd_of_pos dx (by positivity : 0<x^2)
  have ed : C*G=D := Nat.div_mul_cancel (Nat.gcd_dvd_left D x)
  have cp : 0<C := Nat.pos_of_dvd_of_pos ⟨G,ed.symm⟩ dip
  have cx : C∣x := (least_complement hx dx).1
  have ex : (x/C)*C=x := Nat.div_mul_cancel cx
  have shift : f*C∣f*D := ⟨G,by rw [←ed]; ring⟩
  have identity : x+n*D+f*D=((x/C)*(1+5*D))*C := by
    calc
      x+n*D+f*D = x+(n+f)*D := by ring
      _ = x*(1+5*D) := by rw [nf]; ring
      _ = ((x/C)*C)*(1+5*D) := congrArg (fun z : ℕ => z*(1+5*D)) ex.symm
      _ = ((x/C)*(1+5*D))*C := by ring
  change f*C∣x+n*D ↔ f∣(x/C)*(1+5*D)
  calc
    f*C∣x+n*D ↔ f*C∣x+n*D+f*D := (Nat.dvd_add_iff_left shift).symm
    _ ↔ f*C∣((x/C)*(1+5*D))*C := by rw [identity]
    _ ↔ f∣(x/C)*(1+5*D) := Nat.mul_dvd_mul_iff_right cp

theorem second_of_unscaled_square_divisor {x n D : ℕ} (lo : n<5*x)
    (dx : D∣x^2) (hit : 5*x-n∣1+5*D) : atDenominator x (5*x-n) n :=
  (second_all_at_iff lo).mpr ⟨D,dx,dvd_mul_of_dvd_right hit _⟩

theorem prime_branches_at_iff {p x : ℕ} (hp : p.Prime) (lo : p<5*x) (hi : 5*x≤3*p) :
    (atDenominator x (5*x-p) 1 ↔ ∃ D : ℕ, D∣x^2 ∧ 5*x-p∣x+D) ∧
    (atDenominator x (5*x-p) p ↔ ∃ D : ℕ, D∣x^2 ∧ 5*x-p∣1+5*D) := by
  have cp : x.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun d => (not_le_of_lt (by omega : x<p))
      (Nat.le_of_dvd (by omega : 0<x) d))).symm
  exact ⟨first_at_iff lo cp,second_at_iff lo cp⟩

end SierpinskiSquareDivisors
