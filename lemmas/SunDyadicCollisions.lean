prelude
import Init.Data.AC
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Lemmas
import Init.RCases

/-! Integer parameters for ordered collisions of two-square sums on a fixed
pair of coordinate residue classes. No primality hypotheses on the modulus
or on either primitive direction are needed. -/
namespace SunDyadicCollisions

structure Parameters where
  a : Nat
  b : Nat
  g : Nat
  t : Nat
deriving DecidableEq

/-- Differences are a common positive scale times the primitive direction
(a,b). The sums are the swapped direction (b,a) times a second scale. -/
structure Fits (P : Parameters) (x y z w : Nat) : Prop where
  a_pos : 0 < P.a
  b_pos : 0 < P.b
  g_pos : 0 < P.g
  t_pos : 0 < P.t
  primitive : P.a.Coprime P.b
  dx : x = z + P.g*P.a
  dy : w = y + P.g*P.b
  sx : x+z = P.b*P.t
  sy : w+y = P.a*P.t

private theorem diff_dvd {m a d : Nat} (h : (a+d)%m=a%m) : m ∣ d := by
  obtain ⟨i,j,hi⟩ := Nat.mod_eq_mod_iff.mp h
  have equal : d%m=0%m := Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
  exact Nat.dvd_of_mod_eq_zero (by simpa using equal)

/-- A collision is diagonal or has exactly one of the two strict orientations. -/
theorem collision_cases {x y z w : Nat} (h : x^2+y^2=z^2+w^2) :
    (x=z ∧ y=w) ∨ (z<x ∧ y<w) ∨ (x<z ∧ w<y) := by
  rcases Nat.lt_trichotomy z x with lt|eq|lt
  · have hs := Nat.pow_lt_pow_left lt (by decide : (2:Nat) ≠ 0)
    exact Or.inr (Or.inl ⟨lt, (Nat.pow_lt_pow_iff_left (by decide : (2:Nat) ≠ 0)).mp (by omega)⟩)
  · rw [eq] at h
    exact Or.inl ⟨eq.symm, (Nat.pow_left_inj (by decide : (2:Nat) ≠ 0)).mp (by omega)⟩
  · have hs := Nat.pow_lt_pow_left lt (by decide : (2:Nat) ≠ 0)
    exact Or.inr (Or.inr ⟨lt, (Nat.pow_lt_pow_iff_left (by decide : (2:Nat) ≠ 0)).mp (by omega)⟩)

private theorem square_difference (z u : Nat) :
    (z+u)^2 = z^2 + u*((z+u)+z) := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
  ac_rfl

/-- Every nondiagonal collision, oriented by x>z, has primitive parameters.
The congruence modulus divides its difference scale g. -/
theorem parameterize {x y z w M : Nat} (orient : z<x)
    (collision : x^2+y^2=z^2+w^2)
    (xclass : x%M=z%M) (yclass : w%M=y%M) :
    ∃ P : Parameters, Fits P x y z w ∧ M ∣ P.g := by
  have rising : y < w := by
    have hs := Nat.pow_lt_pow_left orient (by decide : (2:Nat) ≠ 0)
    by_cases le : w ≤ y
    · have := Nat.pow_le_pow_left le 2
      omega
    · omega
  let u := x-z
  let v := w-y
  let g := u.gcd v
  have hu : 0<u := by dsimp [u]; omega
  have hv : 0<v := by dsimp [v]; omega
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have dx : x=z+u := by dsimp [u]; omega
  have dy : w=y+v := by dsimp [v]; omega
  have ug : M ∣ u := diff_dvd (dx ▸ xclass)
  have vg : M ∣ v := diff_dvd (dy ▸ yclass)
  have fits_g : M ∣ g := Nat.dvd_gcd ug vg
  obtain ⟨a,b,cop,ha,hb⟩ := Nat.exists_coprime u v
  have ua : u=g*a := by simpa only [Nat.mul_comm a] using ha
  have vb : v=g*b := by simpa only [Nat.mul_comm b] using hb
  have apos : 0<a := by
    by_cases zero : a=0
    · rw [zero,Nat.mul_zero] at ua
      omega
    · omega
  have bpos : 0<b := by
    by_cases zero : b=0
    · rw [zero,Nat.mul_zero] at vb
      omega
    · omega
  have sx : x^2 = z^2+u*(x+z) := by rw [dx]; exact square_difference z u
  have sy : w^2 = y^2+v*(w+y) := by rw [dy]; exact square_difference y v
  have bal : u*(x+z)=v*(w+y) := by omega
  have scaled : g*(a*(x+z)) = g*(b*(w+y)) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← ua,← vb]
    exact bal
  have primitive_balance : a*(x+z)=b*(w+y) := Nat.eq_of_mul_eq_mul_left hg scaled
  have divides : b ∣ x+z := cop.symm.dvd_of_dvd_mul_left (by
    rw [primitive_balance]; exact Nat.dvd_mul_right ..)
  obtain ⟨t,ht⟩ := divides
  have time : 0<t := by
    by_cases zero : t=0
    · simp [zero] at ht; omega
    · omega
  have other : w+y=a*t := by
    apply Nat.eq_of_mul_eq_mul_left bpos
    rw [← primitive_balance,ht]
    ac_rfl
  refine ⟨⟨a,b,g,t⟩, ⟨apos,bpos,hg,time,cop,?_,?_,ht,other⟩,fits_g⟩
  · exact dx.trans (congrArg (z+·) ua)
  · exact dy.trans (congrArg (y+·) vb)

/-- The four parameters recover all four ordered coordinates. -/
theorem coordinates_unique {P : Parameters} {x y z w x' y' z' w' : Nat}
    (h : Fits P x y z w) (h' : Fits P x' y' z' w') :
    x=x' ∧ y=y' ∧ z=z' ∧ w=w' := by
  obtain ⟨_,_,_,_,_,hx,hy,hs,ht⟩ := h
  obtain ⟨_,_,_,_,_,hx',hy',hs',ht'⟩ := h'
  omega

private theorem gcd_differences {P : Parameters} {x y z w : Nat} (h : Fits P x y z w) :
    (x-z).gcd (w-y) = P.g := by
  have dx := h.dx
  have dy := h.dy
  rw [show x-z=P.g*P.a by omega, show w-y=P.g*P.b by omega, Nat.gcd_mul_left,
    h.primitive.gcd_eq_one, Nat.mul_one]

/-- The primitive normalization also gives unique parameters for one
oriented coordinate quadruple. -/
theorem parameters_unique {P Q : Parameters} {x y z w : Nat}
    (h : Fits P x y z w) (j : Fits Q x y z w) : P=Q := by
  have g := (gcd_differences h).symm.trans (gcd_differences j)
  have a : P.a=Q.a := by
    apply Nat.eq_of_mul_eq_mul_left j.g_pos
    have u := h.dx
    rw [g] at u
    have := j.dx
    omega
  have b : P.b=Q.b := by
    apply Nat.eq_of_mul_eq_mul_left j.g_pos
    have u := h.dy
    rw [g] at u
    have := j.dy
    omega
  have t : P.t=Q.t := by
    apply Nat.eq_of_mul_eq_mul_left j.b_pos
    have u := h.sx
    rw [b] at u
    exact u.symm.trans j.sx
  cases P
  cases Q
  cases a
  cases b
  cases g
  cases t
  rfl

/-- The coordinate residues determine both residues of the scaled sums. -/
theorem time_residues {P : Parameters} {x y z w X Y M : Nat} (h : Fits P x y z w)
    (hx : x%M=X%M) (hz : z%M=X%M) (hy : y%M=Y%M) (hw : w%M=Y%M) :
    (P.b*P.t)%M=(2*X)%M ∧ (P.a*P.t)%M=(2*Y)%M := by
  constructor
  · rw [← h.sx, Nat.two_mul, Nat.add_mod x, hx, hz, ← Nat.add_mod]
  · rw [← h.sy, Nat.two_mul, Nat.add_mod w, hw, hy, ← Nat.add_mod]

private theorem time_ordered {a b t u M : Nat} (cop : a.Coprime b) (le : t ≤ u)
    (ha : (a*u)%M=(a*t)%M) (hb : (b*u)%M=(b*t)%M) : u%M=t%M := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.mul_add] at ha hb
  have da := diff_dvd ha
  have db := diff_dvd hb
  have dvd := Nat.dvd_gcd da db
  rw [Nat.gcd_mul_right, cop.gcd_eq_one, Nat.one_mul] at dvd
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, Nat.add_zero, Nat.mod_mod]

/-- At fixed primitive direction and fixed coordinate residue classes, t
belongs to at most one class modulo M. This holds for composite M as well. -/
theorem time_unique_mod {a b t u M : Nat} (cop : a.Coprime b)
    (ha : (a*t)%M=(a*u)%M) (hb : (b*t)%M=(b*u)%M) : t%M=u%M := by
  rcases Nat.le_total u t with h|h
  · exact time_ordered cop h ha hb
  · exact (time_ordered cop h ha.symm hb.symm).symm

/-- For an L-by-L coordinate box the difference scale and the sum scale
have the bounds used to count collisions in a fixed primitive direction. -/
theorem box_bounds {P : Parameters} {x y z w L : Nat} (h : Fits P x y z w)
    (hx : x≤L) (hw : w≤L) :
    P.g*max P.a P.b ≤ L ∧ P.t*max P.a P.b ≤ 2*L := by
  have dx := h.dx
  have dy := h.dy
  have sx := h.sx
  have sy := h.sy
  rw [Nat.mul_comm P.a P.t] at sy
  rw [Nat.mul_comm P.b P.t] at sx
  rcases Nat.le_total P.a P.b with d|d
  · rw [Nat.max_eq_right d]; omega
  · rw [Nat.max_eq_left d]; omega

#print axioms collision_cases
#print axioms parameterize
#print axioms coordinates_unique
#print axioms parameters_unique
#print axioms time_residues
#print axioms time_unique_mod
#print axioms box_bounds

/-- With m=max(a,b), the direction satisfies m≤L/M. The quotients g/M and
t/M can be counted in intervals whose lengths decrease with m. -/
theorem quotient_bounds {P : Parameters} {x y z w L M : Nat} (h : Fits P x y z w)
    (modulus : 0<M) (scale : M ∣ P.g) (hx : x≤L) (hw : w≤L) :
    max P.a P.b ≤ L/M ∧
      (P.g/M)*max P.a P.b ≤ L/M ∧ (P.t/M)*max P.a P.b ≤ 2*L/M := by
  let m := max P.a P.b
  obtain ⟨gb,tb⟩ := box_bounds h hx hw
  have charge (q B : Nat) (bound : q*m ≤ B) : (q/M)*m ≤ B/M := by
    apply (Nat.le_div_iff_mul_le modulus).mpr
    calc
      (q/M*m)*M = (q/M*M)*m := by ac_rfl
      _ ≤ q*m := Nat.mul_le_mul_right m (Nat.div_mul_le_self q M)
      _ ≤ B := bound
  have sm := Nat.le_of_dvd h.g_pos scale
  have direction : m ≤ L/M := (Nat.le_div_iff_mul_le modulus).mpr (calc
    m*M = M*m := Nat.mul_comm ..
    _ ≤ P.g*m := Nat.mul_le_mul_right m sm
    _ ≤ L := gb)
  exact ⟨direction,charge P.g L gb,charge P.t (2*L) tb⟩

/-- The quotients by M recover the two scales once their residues are known.
For g the residue is zero. For t it comes from the two coordinate classes. -/
theorem quotient_code_unique {a b g g' t t' M : Nat} (cop : a.Coprime b)
    (hg : M ∣ g) (hg' : M ∣ g') (gcode : g/M=g'/M) (tcode : t/M=t'/M)
    (ha : (a*t)%M=(a*t')%M) (hb : (b*t)%M=(b*t')%M) : g=g' ∧ t=t' := by
  constructor
  · exact (Nat.div_mul_cancel hg).symm.trans ((congrArg (·*M) gcode).trans (Nat.div_mul_cancel hg'))
  · have rem := time_unique_mod cop ha hb
    calc
      t = t%M + M*(t/M) := (Nat.mod_add_div ..).symm
      _ = t'%M + M*(t'/M) := by rw [rem,tcode]
      _ = t' := Nat.mod_add_div ..

#print axioms quotient_bounds
#print axioms quotient_code_unique

end SunDyadicCollisions
