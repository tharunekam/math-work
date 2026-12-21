import Mathlib

/-! Primitive factors of the specific norm x²+5y² with x+y=1. -/
namespace Sierpinski.AdaptiveNorm

private abbrev V := ℤ × ℤ
private def norm (u : V) : ℤ := u.1^2+5*u.2^2
private def dot (u v : V) : ℤ := u.1*v.1+5*u.2*v.2
private def det (u v : V) : ℤ := u.1*v.2-u.2*v.1
private def member (r p : ℤ) (u : V) : Prop := r∣u.1-p*u.2
private def basis (r p : ℤ) (u v : V) : Prop := member r p u ∧ member r p v ∧ (det u v)^2=r^2
private def addV (u v : V) : V := (u.1+v.1,u.2+v.2)
private def subV (u v : V) : V := (u.1-v.1,u.2-v.2)

private theorem norm_nn (u : V) : 0≤norm u := by unfold norm; positivity

private theorem determinant_identity (u v : V) : norm u*norm v-(dot u v)^2=5*(det u v)^2 := by
  unfold norm dot det
  ring

private theorem basis_swap {r p : ℤ} {u v : V} (h : basis r p u v) : basis r p v u := by
  refine ⟨h.2.1,h.1,?_⟩
  calc
    (det v u)^2=(det u v)^2 := by unfold det; ring
    _=r^2 := h.2.2

private theorem basis_add {r p : ℤ} {u v : V} (h : basis r p u v) : basis r p u (addV v u) := by
  refine ⟨h.1,?_,?_⟩
  · have hh := dvd_add h.2.1 h.1
    change r∣(v.1+u.1)-p*(v.2+u.2)
    convert hh using 1 <;> ring
  · calc
      (det u (addV v u))^2=(det u v)^2 := by simp only [det,addV]; ring
      _=r^2 := h.2.2

private theorem basis_sub {r p : ℤ} {u v : V} (h : basis r p u v) : basis r p u (subV v u) := by
  refine ⟨h.1,?_,?_⟩
  · have hh := dvd_sub h.2.1 h.1
    change r∣(v.1-u.1)-p*(v.2-u.2)
    convert hh using 1 <;> ring
  · calc
      (det u (subV v u))^2=(det u v)^2 := by simp only [det,subV]; ring
      _=r^2 := h.2.2

private theorem reduced_basis (r p : ℤ) :
    ∃ u v : V, basis r p u v ∧ norm u≤norm v ∧
      -norm u≤2*dot u v ∧ 2*dot u v≤norm u := by
  classical
  let qualifies (n : ℕ) := ∃ u v : V, basis r p u v ∧ (norm u+norm v).toNat=n
  have initial : basis r p (r,0) (p,1) := by
    simp [basis,member,det]
  have ex : ∃ n, qualifies n := ⟨_,⟨(r,0),(p,1),initial,rfl⟩⟩
  obtain ⟨a,b,ab,sab⟩ := Nat.find_spec ex
  have sorted : ∃ u v : V, basis r p u v ∧ norm u≤norm v ∧ (norm u+norm v).toNat=Nat.find ex := by
    rcases le_total (norm a) (norm b) with small | large
    · exact ⟨a,b,ab,small,sab⟩
    · exact ⟨b,a,basis_swap ab,large,by rwa [add_comm]⟩
  obtain ⟨u,v,uv,order,total⟩ := sorted
  have least (w z : V) (hz : basis r p w z) : norm u+norm v≤norm w+norm z := by
    have hle := Nat.find_min' ex (show qualifies ((norm w+norm z).toNat) from ⟨w,z,hz,rfl⟩)
    rw [←total] at hle
    have hu := norm_nn u
    have hv := norm_nn v
    have hw := norm_nn w
    have hz' := norm_nn z
    omega
  have plus := least u (addV v u) (basis_add uv)
  have minus := least u (subV v u) (basis_sub uv)
  have add_formula : norm (addV v u)=norm u+norm v+2*dot u v := by simp only [norm,addV,dot]; ring
  have sub_formula : norm (subV v u)=norm u+norm v-2*dot u v := by simp only [norm,subV,dot]; ring
  rw [add_formula] at plus
  rw [sub_formula] at minus
  exact ⟨u,v,uv,order,by omega,by omega⟩

private theorem square_eight (a : ℤ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
  have congr : a ≡ a%8 [ZMOD 8] := by change a%8=(a%8)%8; simp
  have pow := congr.pow 2
  change a^2%8=(a%8)^2%8 at pow
  have rs : a%8=0 ∨ a%8=1 ∨ a%8=2 ∨ a%8=3 ∨ a%8=4 ∨ a%8=5 ∨ a%8=6 ∨ a%8=7 := by omega
  rcases rs with r | r | r | r | r | r | r | r <;> rw [r] at pow <;> norm_num at pow <;> omega

private theorem no_twice {r : ℤ} (cls : r%4=1) (u : V) : norm u ≠ 2*r := by
  have a := square_eight u.1
  have b := square_eight u.2
  unfold norm
  omega

/-- A represented residue class furnishes an aligned norm of r itself for
every positive r equal to 1 mod 4, with no primality hypothesis. -/
theorem aligned_norm {p r : ℤ} (hr : 0<r) (cls : r%4=1) (root : r∣p^2+5) :
    ∃ a b : ℤ, a^2+5*b^2=r ∧ r∣a-p*b := by
  obtain ⟨u,v,lattice,order,lo,hi⟩ := reduced_basis r p
  have det_eq := determinant_identity u v
  rw [lattice.2.2] at det_eq
  have nr := norm_nn u
  have posr : 0<r^2 := sq_pos_of_pos hr
  have pos : 0<norm u := by
    by_contra! h
    have eq : norm u=0 := by omega
    rw [eq,zero_mul] at det_eq
    nlinarith only [det_eq,posr,sq_nonneg (dot u v)]
  have z := mul_nonneg (sub_nonneg.mpr hi) (show 0≤norm u+2*dot u v by omega)
  have ord := mul_le_mul_of_nonneg_left order nr
  have small : norm u<3*r := by
    by_contra! hh
    have sq := mul_le_mul hh hh (show 0≤3*r by omega) nr
    nlinarith only [sq,z,ord,det_eq,posr]
  obtain ⟨m,hm⟩ := lattice.1
  obtain ⟨n,hn⟩ := root
  have divides : r∣norm u := by
    refine ⟨m*(u.1+p*u.2)+n*u.2^2,?_⟩
    calc
      norm u=(u.1-p*u.2)*(u.1+p*u.2)+(p^2+5)*u.2^2 := by unfold norm; ring
      _=r*(m*(u.1+p*u.2)+n*u.2^2) := by rw [hm,hn]; ring
  obtain ⟨t,ht⟩ := divides
  have tpos : 0<t := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hr.le h
    omega
  have tsmall : t<3 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hr.le
    nlinarith only [this,small,ht]
  have one : t=1 := by
    have two := no_twice cls u
    by_contra! non
    have eq : t=2 := by omega
    rw [eq,mul_comm] at ht
    exact two ht
  rw [one,mul_one] at ht
  exact ⟨u.1,u.2,ht,⟨m,hm⟩⟩

/-- Split a *specified* element x+y√−5 using an aligned norm of r. -/
theorem split_aligned {x y p r a b : ℤ} (hr : r≠0) (norm_ab : a^2+5*b^2=r)
    (ab : r∣a-p*b) (xy : r∣x-p*y) (root : r∣p^2+5) :
    ∃ c e : ℤ, a*c-5*b*e=x ∧ a*e+b*c=y ∧
      r*(c^2+5*e^2)=x^2+5*y^2 := by
  obtain ⟨i,hi⟩ := ab
  obtain ⟨j,hj⟩ := xy
  obtain ⟨k,hk⟩ := root
  have prod : r∣x*a+5*y*b := by
    refine ⟨j*a+y*p*i+y*b*k,?_⟩
    calc
      x*a+5*y*b=(x-p*y)*a+y*p*(a-p*b)+y*b*(p^2+5) := by ring
      _=r*(j*a+y*p*i+y*b*k) := by rw [hj,hi,hk]; ring
  have diff : r∣y*a-x*b := by
    refine ⟨y*i-b*j,?_⟩
    calc
      y*a-x*b=y*(a-p*b)-b*(x-p*y) := by ring
      _=r*(y*i-b*j) := by rw [hi,hj]; ring
  obtain ⟨c,hc⟩ := prod
  obtain ⟨e,he⟩ := diff
  have first : a*c-5*b*e=x := by
    apply mul_left_cancel₀ hr
    calc
      r*(a*c-5*b*e)=a*(r*c)-5*b*(r*e) := by ring
      _=a*(x*a+5*y*b)-5*b*(y*a-x*b) := by rw [←hc,←he]
      _=(a^2+5*b^2)*x := by ring
      _=r*x := by rw [norm_ab]
  have second : a*e+b*c=y := by
    apply mul_left_cancel₀ hr
    calc
      r*(a*e+b*c)=a*(r*e)+b*(r*c) := by ring
      _=a*(y*a-x*b)+b*(x*a+5*y*b) := by rw [←hc,←he]
      _=(a^2+5*b^2)*y := by ring
      _=r*y := by rw [norm_ab]
  refine ⟨c,e,first,second,?_⟩
  calc
    r*(c^2+5*e^2)=(a^2+5*b^2)*(c^2+5*e^2) := by rw [norm_ab]
    _=(a*c-5*b*e)^2+5*(a*e+b*c)^2 := by ring
    _=x^2+5*y^2 := by rw [first,second]

/-- The two explicit Bezout identities certify primitive factor pairs. -/
theorem primitive_quadratic_factors {p r x y : ℤ} (hr : 0<r) (cls : r%4=1)
    (root : r∣p^2+5) (alignment : r∣x-p*y) (sum_one : x+y=1) :
    ∃ a b c e : ℤ, a^2+5*b^2=r ∧ r∣a-p*b ∧ a*c-5*b*e=x ∧ a*e+b*c=y ∧
      r*(c^2+5*e^2)=x^2+5*y^2 ∧
      a*(c+e)+b*(c-5*e)=1 ∧ c*(a+b)+e*(a-5*b)=1 := by
  obtain ⟨a,b,nab,align⟩ := aligned_norm hr cls root
  obtain ⟨c,e,one,two,nce⟩ := split_aligned hr.ne' nab align alignment root
  refine ⟨a,b,c,e,nab,align,one,two,nce,?_,?_⟩
  · linear_combination one+two+sum_one
  · linear_combination one+two+sum_one

end Sierpinski.AdaptiveNorm
