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

end SierpinskiNormalForms
