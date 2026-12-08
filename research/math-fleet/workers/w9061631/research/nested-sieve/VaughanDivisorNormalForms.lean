import VaughanNormalForms

/-! Divisor normal forms for arbitrary positive inputs, including nonprimitive
first denominators. The multiplier in the second form records exactly which
part of the common scale remains in the weighted sum. -/
namespace SierpinskiNormalForms

theorem branch_scale_same {n L h : ℕ} (hh : 0<h) (H : branch n L) :
    branch (h*n) L := by
  obtain ⟨x,a,b,lo,hi,da,db,hit⟩ := H
  have l := Nat.mul_lt_mul_of_pos_left lo hh
  have u := Nat.mul_le_mul_left h hi
  have off : 5*(h*x)-h*n=h*(5*x-n) := by rw [Nat.mul_sub]; congr 1 <;> ring
  refine ⟨h*x,h*a,h*b,by nlinarith only [l],by nlinarith only [u],
    Nat.mul_dvd_mul_left h da,Nat.mul_dvd_mul_left h db,?_⟩
  rw [off,show h*a+L*(h*b)=h*(a+L*b) by ring]
  exact Nat.mul_dvd_mul_left h hit

theorem branch_scale_weight {n L h : ℕ} (hh : 0<h) (H : branch n L) :
    branch (h*n) (h*L) := by
  obtain ⟨x,a,b,lo,hi,da,db,hit⟩ := H
  have l := Nat.mul_lt_mul_of_pos_left lo hh
  have u := Nat.mul_le_mul_left h hi
  have off : 5*(h*x)-h*n=h*(5*x-n) := by rw [Nat.mul_sub]; congr 1 <;> ring
  refine ⟨h*x,h*a,b,by nlinarith only [l],by nlinarith only [u],
    Nat.mul_dvd_mul_left h da,db.trans ⟨h,by ring⟩,?_⟩
  rw [off,show h*a+(h*L)*b=h*(a+L*b) by ring]
  exact Nat.mul_dvd_mul_left h hit

/-- Remove the common part of gcd(a,b) and the offset. The remaining
coefficient L is retained literally, even if it contains the removed scale. -/
theorem weighted_factorization {n x a b L : ℕ} (low : n<5*x) (high : 5*x≤3*n)
    (da : a∣x) (db : b∣x) (dw : 5*x-n∣a+L*b) :
    ∃ g N s k t F : ℕ, 0<g ∧ 0<N ∧ 0<s ∧ 0<k ∧ 0<t ∧ 0<F ∧
      n=g*N ∧ x=g*(s*t*k) ∧ 5*(s*t*k)=N+F ∧ F≤2*N ∧ F∣s+L*k := by
  let d := 5*x-n
  have hx : 0<x := by omega
  have dn : 0<d := by dsimp [d]; omega
  obtain ⟨c,s,k,hc,sk,ea,eb⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left b (Nat.pos_of_dvd_of_pos da hx))
  have cx : c∣x := (show c∣a from ⟨s,by rw [ea]; ring⟩).trans da
  obtain ⟨y,ey⟩ := cx
  have sy : s∣y := (Nat.mul_dvd_mul_iff_left hc).mp (by
    simpa only [ea,ey,Nat.mul_comm s c] using da)
  have ky : k∣y := (Nat.mul_dvd_mul_iff_left hc).mp (by
    simpa only [eb,ey,Nat.mul_comm k c] using db)
  obtain ⟨t,et⟩ := sk.mul_dvd_of_dvd_of_dvd sy ky
  obtain ⟨g,c',F,hg,cop,ec,ef⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left d hc)
  have gc : g∣c := ⟨c',by rw [ec]; ring⟩
  have gd : g∣d := ⟨F,by rw [ef]; ring⟩
  have gx : g∣x := gc.trans ⟨y,ey⟩
  have gn : g∣n := by
    have delta : 5*x-d=n := by dsimp [d]; omega
    simpa only [delta] using Nat.dvd_sub (gx.trans (show x∣5*x from ⟨5,by ring⟩)) gd
  obtain ⟨N,en⟩ := gn
  let T := c'*t
  have ex : x=g*(s*T*k) := by dsimp [T]; rw [ey,et,ec]; ring
  have npos : 0<N := Nat.pos_of_dvd_of_pos ⟨g,by rw [en]; ring⟩ (by omega : 0<n)
  have sp : 0<s := Nat.pos_of_dvd_of_pos ⟨g*T*k,by rw [ex]; ring⟩ hx
  have kp : 0<k := Nat.pos_of_dvd_of_pos ⟨g*s*T,by rw [ex]; ring⟩ hx
  have tp : 0<T := Nat.pos_of_dvd_of_pos ⟨g*s*k,by rw [ex]; ring⟩ hx
  have fp : 0<F := Nat.pos_of_dvd_of_pos ⟨g,ef⟩ dn
  have sum : 5*(s*T*k)=N+F := by
    apply Nat.mul_left_cancel hg
    calc
      g*(5*(s*T*k))=5*x := by rw [ex]; ring
      _ = n+d := by dsimp [d]; omega
      _ = g*(N+F) := by rw [en,ef]; ring
  have ub : 5*(s*T*k)≤3*N := Nat.le_of_mul_le_mul_left (by
    calc
      g*(5*(s*T*k))=5*x := by rw [ex]; ring
      _ ≤ 3*n := high
      _ = g*(3*N) := by rw [en]; ring) hg
  have scaled : F*g∣(c'*(s+L*k))*g := by
    have original : a+L*b=(c'*(s+L*k))*g := by rw [ea,eb,ec]; ring
    simpa only [←ef,←original] using dw
  have red := (Nat.mul_dvd_mul_iff_right hg).mp scaled
  exact ⟨g,N,s,k,T,F,hg,npos,sp,kp,tp,fp,en,ex,sum,by omega,cop.symm.dvd_of_dvd_mul_left red⟩

private theorem vaughan_from_factors {N s t k F : ℕ} (hs : 0<s) (ht : 0<t)
    (hk : 0<k) (sum : 5*(s*t*k)=N+F) (hit : F∣s+k) : vaughan N := by
  obtain ⟨r,eqn⟩ := hit
  have hr : 0<r := Nat.pos_of_dvd_of_pos ⟨F,by rw [eqn]; ring⟩ (by omega : 0<s+k)
  have idn : 5*r*s*t*k=r*N+(s+k) := by
    calc
      5*r*s*t*k = r*(5*(s*t*k)) := by ring
      _ = r*(N+F) := by rw [sum]
      _ = r*N+(s+k) := by rw [eqn]; ring
  have pos : 0<5*r*s*t := by positivity
  have succ : (5*r*s*t-1)+1=5*r*s*t := by omega
  have d := congrArg (fun z : ℕ => z*k) succ
  change ((5*r*s*t-1)+1)*k=5*r*s*t*k at d
  rw [Nat.add_mul,Nat.one_mul] at d
  exact ⟨r,s,t,hr,hs,ht,k,by omega⟩

theorem first_iff_divisor_vaughan {n : ℕ} (hn : 0<n) :
    branch n 1 ↔ ∃ N : ℕ, N∣n ∧ vaughan N := by
  constructor
  · rintro ⟨x,a,b,lo,hi,ad,bd,hit⟩
    obtain ⟨g,N,s,k,t,F,_,_,hs,hk,ht,_,en,_,sum,_,fh⟩ :=
      weighted_factorization lo hi ad bd hit
    exact ⟨N,⟨g,by rw [en]; ring⟩,vaughan_from_factors hs ht hk sum
      (by simpa only [Nat.one_mul] using fh)⟩
  · rintro ⟨N,⟨g,en⟩,v⟩
    have hg : 0<g := Nat.pos_of_dvd_of_pos ⟨N,by rw [en]; ring⟩ hn
    have r := branch_scale_same hg (vaughan_to_first v)
    simpa only [en,Nat.mul_comm g N] using r


/-- The bounded Type-I form after splitting two positive scales. -/
def divisorTypeI (n : ℕ) : Prop :=
  ∃ g h N A D F : ℕ, 0<g ∧ 0<h ∧ 0<N ∧ 0<A ∧ 0<D ∧ 0<F ∧
    n=g*h*N ∧ F≤2*N ∧ F∣5*g*A^2*D+1 ∧ 5*A*D∣N+F

theorem second_to_divisor_typeI {n : ℕ} (H : branch n n) : divisorTypeI n := by
  obtain ⟨x,a,b,lo,hi,ad,bd,hit⟩ := H
  obtain ⟨g,M,u,A,D,f,hg,hM,hu,hA,hD,hf,en,_,sum,cap,weight⟩ :=
    weighted_factorization lo hi ad bd hit
  obtain ⟨h,F,N,hh,cop,ef,eM⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left M hf)
  have hd : h∣f := ⟨F,by rw [ef]; ring⟩
  have hn : h∣n := ⟨g*N,by rw [en,eM]; ring⟩
  have hsum : h∣u+n*A := hd.trans weight
  have ud : h∣u := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hn A)).mpr hsum
  obtain ⟨U,eU⟩ := ud
  have hN : 0<N := Nat.pos_of_dvd_of_pos ⟨h,eM⟩ hM
  have fp : 0<F := Nat.pos_of_dvd_of_pos ⟨h,ef⟩ hf
  have step : N+F=5*A*D*U := by
    apply Nat.mul_left_cancel hh
    calc
      h*(N+F)=M+f := by rw [eM,ef]; ring
      _ = 5*(u*D*A) := sum.symm
      _ = h*(5*A*D*U) := by rw [eU]; ring
  have newCap : F≤2*N := Nat.le_of_mul_le_mul_left (by
    calc
      h*F = f := by rw [ef]; ring
      _ ≤ 2*M := cap
      _ = h*(2*N) := by rw [eM]; ring) hh
  have norm : F∣U+g*N*A := by
    apply (Nat.mul_dvd_mul_iff_right hh).mp
    have rhs : u+n*A=(U+g*N*A)*h := by rw [eU,en,eM]; ring
    simpa only [←ef,←rhs] using weight
  obtain ⟨w,ew⟩ := norm
  have all : F∣N*(5*g*A^2*D+1)+F := by
    refine ⟨5*A*D*w,?_⟩
    calc
      N*(5*g*A^2*D+1)+F=(5*A*D)*(U+g*N*A) := by nlinarith only [step]
      _ = F*(5*A*D*w) := by rw [ew]; ring
  have prod : F∣N*(5*g*A^2*D+1) := (Nat.dvd_add_iff_left (dvd_refl F)).mpr all
  exact ⟨g,h,N,A,D,F,hg,hh,hN,hA,hD,fp,by rw [en,eM]; ring,newCap,
    cop.dvd_of_dvd_mul_left prod,U,step⟩

theorem divisor_typeI_to_second {n : ℕ} (H : divisorTypeI n) : branch n n := by
  obtain ⟨g,h,N,A,D,F,hg,hh,_,_,_,fp,en,cap,fac,U,step⟩ := H
  let x := A*D*U
  have ex : N+F=5*x := by dsimp [x]; rw [step]; ring
  have low : N<5*x := by omega
  have high : 5*x≤3*N := by omega
  have delta : 5*x-N=F := by omega
  have sum : F∣U+(g*N)*A+F*(g*A) := by
    have idn : U+(g*N)*A+F*(g*A)=(5*g*A^2*D+1)*U := by
      calc
        U+(g*N)*A+F*(g*A)=U+(N+F)*(g*A) := by ring
        _ = _ := by rw [step]; ring
    rw [idn]
    exact dvd_mul_of_dvd_left fac U
  have fit : F∣U+(g*N)*A := (Nat.dvd_add_iff_left (dvd_mul_right F (g*A))).mpr sum
  have base : branch N (g*N) :=
    ⟨x,U,A,low,high,⟨A*D,by dsimp [x]; ring⟩,⟨D*U,by dsimp [x]; ring⟩,
     by simpa only [delta] using fit⟩
  have out := branch_scale_weight hh (branch_scale_same hg base)
  have nform : n=h*(g*N) := by rw [en]; ring
  simpa only [nform] using out

theorem second_iff_divisor_typeI {n : ℕ} : branch n n ↔ divisorTypeI n :=
  ⟨second_to_divisor_typeI,divisor_typeI_to_second⟩

theorem weighted_iff_divisor_forms {n : ℕ} (hn : 0<n) :
    SierpinskiVaughan.weighted n ↔ (∃ N : ℕ, N∣n ∧ vaughan N) ∨ divisorTypeI n := by
  constructor
  · rintro ⟨x,lo,hi,a,b,ad,bd,h | h⟩
    · exact Or.inl ((first_iff_divisor_vaughan hn).mp
        ⟨x,a,b,lo,hi,ad,bd,by simpa only [Nat.one_mul] using h⟩)
    · exact Or.inr (second_to_divisor_typeI ⟨x,a,b,lo,hi,ad,bd,h⟩)
  · rintro (h | h)
    · obtain ⟨x,a,b,lo,hi,ad,bd,fit⟩ := (first_iff_divisor_vaughan hn).mpr h
      exact ⟨x,lo,hi,a,b,ad,bd,Or.inl (by simpa only [Nat.one_mul] using fit)⟩
    · obtain ⟨x,a,b,lo,hi,ad,bd,fit⟩ := divisor_typeI_to_second h
      exact ⟨x,lo,hi,a,b,ad,bd,Or.inr fit⟩


/-- The second weighted branch cannot hold at any power of five. -/
theorem no_second_five_power (e : ℕ) : ¬branch (5^e) (5^e) := by
  intro H
  obtain ⟨g,h,N,A,D,F,_,_,hn,_,_,hf,en,cap,fac,div⟩ := second_to_divisor_typeI H
  have nd : N∣5^e := ⟨g*h,by rw [en]; ring⟩
  obtain ⟨j,_,eqn⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp nd
  have f5 : ¬5∣F := by
    intro z
    have total := z.trans fac
    have old : 5∣5*g*A^2*D := ⟨g*A^2*D,by ring⟩
    have impossible : 5∣1 := (Nat.dvd_add_iff_right old).mpr total
    exact (by decide : ¬5∣1) impossible
  have sum : 5∣N+F := (show 5∣5*A*D from ⟨A*D,by ring⟩).trans div
  cases j with
  | zero =>
    have one : N=1 := by simpa only [pow_zero] using eqn
    have atLeast := Nat.le_of_dvd (by omega : 0<N+F) sum
    omega
  | succ j =>
    have mult : 5∣N := by rw [eqn,pow_succ]; exact dvd_mul_left 5 (5^j)
    exact f5 ((Nat.dvd_add_iff_right mult).mpr sum)

private theorem no_first_five : ¬branch 5 1 := by
  rintro ⟨x,a,b,lo,hi,da,db,hit⟩
  have hx : 0<x := by omega
  have aa := Nat.le_of_dvd hx da
  have bb := Nat.le_of_dvd hx db
  have pa := Nat.pos_of_dvd_of_pos da hx
  have fit : 5*x-5∣a+b := by simpa only [Nat.one_mul] using hit
  have weight := Nat.le_of_dvd (by omega : 0<a+b) fit
  omega

theorem first_five_power_iff (e : ℕ) : branch (5^e) 1 ↔ 2≤e := by
  constructor
  · intro H
    by_contra! small
    have cases' : e=0 ∨ e=1 := by omega
    rcases cases' with zero | one
    · rw [zero,pow_zero] at H
      obtain ⟨x,_,_,lo,hi,_,_,_⟩ := H
      omega
    · rw [one,pow_one] at H
      exact no_first_five H
  · intro le
    let j := e-2
    have split : e=j+2 := by dsimp [j]; omega
    have base : branch 25 1 := by
      refine ⟨6,2,3,?_⟩
      decide
    have out := branch_scale_same (by positivity : 0<5^j) base
    have form : 5^e=5^j*25 := calc
      5^e = 5^(j+2) := congrArg (fun z : ℕ => (5:ℕ)^z) split
      _ = 5^j*5^2 := pow_add _ _ _
      _ = _ := by norm_num
    simpa only [form] using out

end SierpinskiNormalForms
