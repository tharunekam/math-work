import Init.Data.Rat.Lemmas

namespace SadowskiDouble

private def allowed (u : Int) : Prop :=
  u % 264=1 ∨ u%264=155 ∨ u%264=10 ∨ u%264=230 ∨
  u%264=34 ∨ u%264=254 ∨ u%264=109 ∨ u%264=263

private theorem carry_residue (u v r : Int) (linear : u=23*v+132*r)
    (parity : v%2=r%2) (old : allowed v) : allowed u := by
  have shift : u%264=(155*v)%264 := by omega
  rw [Int.mul_emod] at shift
  unfold allowed at old ⊢
  rw [shift]
  rcases old with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

private theorem square_mono {a b : Int} (ha : 0≤a) (h : a≤b) : a*a≤b*b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right h ha)
    (Int.mul_le_mul_of_nonneg_left h (Int.le_trans ha h))

private theorem small : ∀ y : Fin 24, ∀ x : Fin 133,
    x.val*x.val+32=33*y.val*y.val → allowed (x.val : Int) := by
  set_option maxRecDepth 16000 in
  set_option maxHeartbeats 4000000 in
  unfold allowed
  decide

private theorem descend (u s : Int) (hu : 0<u) (hs : 24≤s)
    (eqn : u*u+32=33*s*s) :
    0<23*u-132*s ∧ 0<23*s-4*u ∧ 23*s-4*u<s ∧
    (23*u-132*s)*(23*u-132*s)+32=33*(23*s-4*u)*(23*s-4*u) := by
  have big := square_mono (a:=24) (by decide) hs
  have h1 : (23*u)*(23*u)-(132*s)*(132*s)=33*(s*s)-16928 := by grind only
  have h2 : (23*s)*(23*s)-(4*u)*(4*u)=s*s+512 := by grind only
  have h3 : (4*u)*(4*u)-(22*s)*(22*s)=44*(s*s)-512 := by grind only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro no
    have bad := square_mono (a:=23*u) (by omega) (b:=132*s) (by omega)
    omega
  · apply Classical.byContradiction
    intro no
    have bad := square_mono (a:=23*s) (by omega) (b:=4*u) (by omega)
    omega
  · apply Classical.byContradiction
    intro no
    have bad := square_mono (a:=4*u) (by omega) (b:=22*s) (by omega)
    omega
  · grind only

set_option maxHeartbeats 600000 in
private theorem pell_residue (s : Nat) : ∀ u : Int, 0<u → u*u+32=33*(s:Int)*s → allowed u := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro u hu he
    by_cases hs : s≤23
    · have lower : 0≤(s:Int) := by omega
      have M := square_mono lower (b:=23) (by omega)
      have e : u*u+32=33*((s:Int)*s) := by grind only
      have ub : u≤132 := by
        apply Classical.byContradiction
        intro no
        have big := square_mono (a:=133) (by decide) (b:=u) (by omega)
        omega
      let x : Fin 133 := ⟨u.toNat, by omega⟩
      let y : Fin 24 := ⟨s,by omega⟩
      have nat_eq : u.toNat*u.toNat+32=33*s*s := by
        apply Int.ofNat_inj.mp
        have h32 : ((32 : Nat) : Int) = 32 := by decide
        have h33 : ((33 : Nat) : Int) = 33 := by decide
        simpa only [Int.natCast_add,Int.natCast_mul,h32,h33,Int.toNat_of_nonneg (by omega : 0≤u)] using he
      have hit := small y x nat_eq
      simpa only [x,Int.toNat_of_nonneg (by omega : 0≤u)] using hit
    · let v := 23*u-132*(s:Int)
      let r := 23*(s:Int)-4*u
      obtain ⟨hv,hr,hlt,eqn⟩ := descend u s hu (by omega) he
      have hrpos : 0≤r := by dsimp [r]; omega
      have cast : (r.toNat:Int)=r := Int.toNat_of_nonneg hrpos
      have lt : r.toNat<s := by dsimp [r]; omega
      have old : allowed v := ih r.toNat lt v hv (by rw [cast]; exact eqn)
      have linear : u=23*v+132*r := by dsimp [v,r]; omega
      have sq (n : Int) : (n*n)%2=n%2 := by
        rw [Int.mul_emod]
        have cover : n%2=0 ∨ n%2=1 := by omega
        rcases cover with h|h <;> rw [h] <;> decide
      have parity : v%2=r%2 := by
        have h : v*v+32=33*(r*r) := by change v*v+32=33*r*r at eqn; grind only
        have vpar := sq v
        have rpar := sq r
        omega
      exact carry_residue u v r linear parity old

theorem parameter_mod_eight (t s : Nat) (pell : s*s=33*t*t+46*t+17) :
    t%8=4 ∨ t%8=7 := by
  have eqn : (s:Int)*s=33*(t:Int)*t+46*t+17 := by exact_mod_cast pell
  have h := pell_residue s (33*(t:Int)+23) (by omega) (by grind only)
  unfold allowed at h
  omega

theorem parameter_residue (t s : Nat) (pell : s*s=33*t*t+46*t+17) :
    t%4=0 ∨ t%4=3 := by
  have h := parameter_mod_eight t s pell
  omega

private theorem sq_mod_four (v : Int) : (v*v)%4=0 ∨ (v*v)%4=1 := by
  rw [Int.mul_emod]
  have cover : v%4=0 ∨ v%4=1 ∨ v%4=2 ∨ v%4=3 := by omega
  rcases cover with h|h|h|h <;> rw [h] <;> decide

/-- Two of the three rational two-descent square conditions already contradict the Pell parameters. -/
theorem no_double_squareclass (t s : Nat) (pell : s*s=33*t*t+46*t+17)
    (x u v : Int) :
    let b := 12*(t:Int)+7
    let c := 12*(t:Int)*t+19*t+8
    ¬(u*u=b*c*x+b ∧ v*v=b*c*x+c) := by
  dsimp only
  rintro ⟨hu,hv⟩
  have h₁ := sq_mod_four u
  have h₂ := sq_mod_four v
  have form : 12*(t:Int)*t+19*t+8=4*(3*(t:Int)*t)+19*t+8 := by grind only
  have hb : (12*(t:Int)+7)%4=3 := by omega
  rw [hu] at h₁
  rw [hv] at h₂
  rcases parameter_residue t s pell with ht|ht
  · have hc : (12*(t:Int)*t+19*t+8)%4=0 := by rw [form]; omega
    obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero hc
    have four : (12*(t:Int)+7)*(12*(t:Int)*t+19*t+8)*x=4*((12*(t:Int)+7)*j*x) := by
      rw [hj]; ac_rfl
    omega
  · have hc : (12*(t:Int)*t+19*t+8)%4=1 := by rw [form]; omega
    omega

private theorem tangent_square (a d e y m : Rat) (hy : y ≠ 0)
    (curve : y^2=a*d*e) (slope : m*(2*y)=a*d+a*e+d*e) :
    ∃ q : Rat, q^2=m^2-d-e := by
  let q := (a*d+a*e-d*e)/(2*y)
  have nz : 2*y ≠ 0 := by grind
  have hq : q*(2*y)=a*d+a*e-d*e := Rat.div_mul_cancel nz
  have id : (a*d+a*e-d*e)^2=(a*d+a*e+d*e)^2-4*(a*d*e)*(d+e) := by grind
  have cancel : (q^2-(m^2-d-e))*(2*y)^2=0 := by
    calc
      _ = (q*(2*y))^2-(m*(2*y))^2+4*y^2*(d+e) := by grind
      _ = 0 := by rw [hq,slope,curve,id]; grind
  exact ⟨q,by grind⟩

private theorem integer_square (q : Rat) (z : Int) (hq : q^2=(z : Rat)) :
    q.num*q.num=z := by
  have same := congrArg Rat.num hq
  rw [Rat.num_pow,Rat.num_intCast] at same
  grind

private theorem tangent_integral_coordinate (b c x : Int) (X Y m : Rat) (hy : Y≠0)
    (curve : Y^2=(X+b)*(X+c)*(X+(b*c:Int)))
    (slope : m*(2*Y)=(X+b)*(X+c)+(X+b)*(X+(b*c:Int))+(X+c)*(X+(b*c:Int)))
    (doubled : m^2-((b:Rat)+c+(b*c:Int))-2*X=(↑(b*c*x):Rat)) :
    ∃ u v : Int, u*u=b*c*x+b ∧ v*v=b*c*x+c := by
  let a := X+b
  let d := X+c
  let e := X+(b*c:Int)
  have H := tangent_square a d e Y m hy curve slope
  have curve' : Y^2=d*a*e := by simpa only [a,d,e] using (show Y^2=(X+c)*(X+b)*(X+(b*c:Int)) by grind)
  have slope' : m*(2*Y)=d*a+d*e+a*e := by dsimp [a,d,e]; grind
  obtain ⟨p,hp⟩ := H
  obtain ⟨q,hq⟩ := tangent_square d a e Y m hy curve' slope'
  refine ⟨p.num,q.num,integer_square p _ ?_,integer_square q _ ?_⟩
  · rw [Rat.intCast_add]
    dsimp [d,e] at hp
    grind
  · rw [Rat.intCast_add]
    dsimp [a,e] at hq
    grind

/-- No finite rational double on the monic model has an integral original abscissa. -/
theorem no_integral_rational_double (t s : Nat) (pell : s*s=33*t*t+46*t+17)
    (x : Int) (X Y m : Rat) (hy : Y≠0) :
    let b := 12*(t:Int)+7
    let c := 12*(t:Int)*t+19*t+8
    ¬(Y^2=(X+b)*(X+c)*(X+(b*c:Int)) ∧
      m*(2*Y)=(X+b)*(X+c)+(X+b)*(X+(b*c:Int))+(X+c)*(X+(b*c:Int)) ∧
      m^2-((b:Rat)+c+(b*c:Int))-2*X=(↑(b*c*x):Rat)) := by
  dsimp only
  rintro ⟨curve,slope,doubled⟩
  obtain ⟨u,v,h⟩ := tangent_integral_coordinate _ _ _ X Y m hy curve slope doubled
  exact no_double_squareclass t s pell x u v h

#print axioms parameter_mod_eight
#print axioms no_integral_rational_double
#print axioms parameter_residue
#print axioms no_double_squareclass
end SadowskiDouble
