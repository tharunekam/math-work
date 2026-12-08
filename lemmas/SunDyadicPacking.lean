prelude
import Init.Data.Fin.Basic
import Init.Data.Int.Pow
import lemmas.SunDyadicCollisions

/-! Encoding the oriented collisions in a dyadic coordinate box.
The code keeps the dyadic bin of the primitive direction followed by
four mixed-radix digits. Every bin has capacity exactly 8·4^k. -/
namespace SunDyadicPacking

open SunDyadicCollisions

structure Oriented (k : Nat) where
  x : Nat
  y : Nat
  z : Nat
  w : Nat
  x_le : x ≤ 2^k
  y_le : y ≤ 2^k
  z_le : z ≤ 2^k
  w_le : w ≤ 2^k
  orientation : z < x
  collision : x^2+y^2=z^2+w^2

private theorem normalized {k : Nat} (c : Oriented k) :
    ∃ P : Parameters, Fits P c.x c.y c.z c.w := by
  have same (u v : Nat) : u%1=v%1 := (Nat.mod_one _).trans (Nat.mod_one _).symm
  obtain ⟨P,h,_⟩ := parameterize (M:=1) c.orientation c.collision (same _ _) (same _ _)
  exact ⟨P,h⟩

/-- Recover the four parameters by gcd and Euclidean division. -/
def parameters {k : Nat} (c : Oriented k) : Parameters :=
  let u := c.x-c.z
  let v := c.w-c.y
  let g := u.gcd v
  ⟨u/g, v/g, g, (c.x+c.z)/(v/g)⟩

theorem parameters_fit {k : Nat} (c : Oriented k) :
    Fits (parameters c) c.x c.y c.z c.w := by
  obtain ⟨P,h⟩ := normalized c
  have dx := h.dx
  have dy := h.dy
  have du : c.x-c.z=P.g*P.a := by omega
  have dv : c.w-c.y=P.g*P.b := by omega
  have eq : parameters c=P := by
    simp only [parameters,du,dv,Nat.gcd_mul_left,h.primitive.gcd_eq_one,Nat.mul_one,
      Nat.mul_div_cancel_left _ h.g_pos,h.sx,Nat.mul_div_cancel_left _ h.b_pos]
  exact eq ▸ h

def bin (P : Parameters) : Nat := (max P.a P.b).log2

private structure Bounds (k j : Nat) (P : Parameters) : Prop where
  level : j ≤ k
  a : P.a-1 < 2^(j+1)
  b : P.b-1 < 2^(j+1)
  g : P.g-1 < 2^(k-j)
  t : P.t-1 < 2^(k+1-j)

private theorem digit_bounds {k : Nat} (c : Oriented k) :
    Bounds k (bin (parameters c)) (parameters c) := by
  let P := parameters c
  let m := max P.a P.b
  let j := m.log2
  have h := parameters_fit c
  have apos : 0 < P.a := h.a_pos
  have gpos : 0 < P.g := h.g_pos
  have tpos : 0 < P.t := h.t_pos
  have am : P.a ≤ m := Nat.le_max_left ..
  have bm : P.b ≤ m := Nat.le_max_right ..
  have mne : m ≠ 0 := by omega
  have lower : 2^j ≤ m := Nat.log2_self_le mne
  have upper : m < 2^(j+1) := Nat.lt_log2_self (n:=m)
  obtain ⟨gb,tb⟩ := box_bounds h c.x_le c.w_le
  change P.g*m ≤ 2^k at gb
  change P.t*m ≤ 2*2^k at tb
  have gm : m ≤ P.g*m := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right m gpos
  have sK : 2^j ≤ 2^k := Nat.le_trans lower (Nat.le_trans gm gb)
  have jk := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp sK
  have cancel (v n : Nat) (jn : j ≤ n) (bound : v*2^j ≤ 2^n) :
      v ≤ 2^(n-j) := by
    apply Nat.le_of_mul_le_mul_right (c:=2^j) ?_ (Nat.pow_pos (by decide))
    rw [← Nat.pow_add,show n-j+j=n by omega]
    exact bound
  have vg := cancel P.g k jk (Nat.le_trans (Nat.mul_le_mul_left _ lower) gb)
  have vt := cancel P.t (k+1) (by omega) (calc
    P.t*2^j ≤ P.t*m := Nat.mul_le_mul_left _ lower
    _ ≤ 2*2^k := tb
    _ = 2^(k+1) := by rw [Nat.pow_succ,Nat.mul_comm])
  change Bounds k j P
  exact ⟨jk,by omega,by omega,by omega,by omega⟩

private theorem join_lt {r m u n : Nat} (hr : r<m) (hu : u<n) : r*n+u < m*n :=
  calc
    _ < r*n+n := Nat.add_lt_add_left hu _
    _ = (r+1)*n := (Nat.succ_mul ..).symm
    _ ≤ m*n := Nat.mul_le_mul_right _ hr

private theorem split_join {r s u v n : Nat} (hu : u<n) (hv : v<n)
    (h : r*n+u=s*n+v) : r=s ∧ u=v := by
  have recover (a b : Nat) (hb : b<n) : (a*n+b)%n=b := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left n a),
      Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hb]
  have low := congrArg (fun x=>x%n) h
  change (r*n+u)%n=(s*n+v)%n at low
  rw [recover _ _ hu,recover _ _ hv] at low
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0<n) (by omega),low⟩

private def packed (k j : Nat) (P : Parameters) : Nat :=
  (((P.a-1)*2^(j+1)+(P.b-1))*2^(k-j)+(P.g-1))*2^(k+1-j)+(P.t-1)

private theorem bin_capacity {k j : Nat} (hj : j≤k) :
    2^(j+1)*2^(j+1)*2^(k-j)*2^(k+1-j)=8*4^k := by
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,
    show j+1+(j+1)+(k-j)+(k+1-j)=3+2*k by omega,Nat.pow_add,Nat.pow_mul]

private theorem packed_lt {k j : Nat} {P : Parameters} (h : Bounds k j P) :
    packed k j P < 8*4^k := by
  rw [← bin_capacity h.level]
  exact join_lt (join_lt (join_lt h.a h.b) h.g) h.t

/-- An explicit bounded code for each oriented collision in the box. -/
def encode {k : Nat} (c : Oriented k) : Fin ((k+1)*(8*4^k)) :=
  let P := parameters c
  let j := bin P
  ⟨j*(8*4^k)+packed k j P,join_lt (Nat.lt_succ_of_le (digit_bounds c).level)
    (packed_lt (digit_bounds c))⟩

private theorem equal_digits {k j : Nat} {P Q : Parameters} (p : Bounds k j P)
    (q : Bounds k j Q) (eq : packed k j P=packed k j Q) :
    P.a-1=Q.a-1 ∧ P.b-1=Q.b-1 ∧ P.g-1=Q.g-1 ∧ P.t-1=Q.t-1 := by
  obtain ⟨hi,t⟩ := split_join p.t q.t eq
  obtain ⟨hi,g⟩ := split_join p.g q.g hi
  obtain ⟨a,b⟩ := split_join p.b q.b hi
  exact ⟨a,b,g,t⟩

private theorem positive_params {P Q : Parameters} {x y z w x' y' z' w' : Nat}
    (p : Fits P x y z w) (q : Fits Q x' y' z' w')
    (ds : P.a-1=Q.a-1 ∧ P.b-1=Q.b-1 ∧ P.g-1=Q.g-1 ∧ P.t-1=Q.t-1) : P=Q := by
  obtain ⟨pa,pb,pg,pt,_,_,_,_,_⟩ := p
  obtain ⟨qa,qb,qg,qt,_,_,_,_,_⟩ := q
  have a : P.a=Q.a := by omega
  have b : P.b=Q.b := by omega
  have g : P.g=Q.g := by omega
  have t : P.t=Q.t := by omega
  cases P
  cases Q
  cases a
  cases b
  cases g
  cases t
  rfl

private theorem oriented_ext {k : Nat} {c d : Oriented k}
    (eq : c.x=d.x ∧ c.y=d.y ∧ c.z=d.z ∧ c.w=d.w) : c=d := by
  obtain ⟨x,y,z,w⟩ := eq
  cases c
  cases d
  cases x
  cases y
  cases z
  cases w
  rfl

/-- The code distinguishes all ordered, oriented collisions. -/
theorem encode_injective {k : Nat} {P Q : Oriented k} (h : encode P=encode Q) : P=Q := by
  have p := digit_bounds P
  have q := digit_bounds Q
  have code := congrArg Fin.val h
  obtain ⟨same,slots⟩ := split_join (packed_lt p) (packed_lt q) code
  change bin (parameters P)=bin (parameters Q) at same
  rw [← same] at q slots
  have pe := positive_params (parameters_fit P) (parameters_fit Q) (equal_digits p q slots)
  have fit := parameters_fit P
  rw [pe] at fit
  exact oriented_ext (coordinates_unique fit (parameters_fit Q))

#print axioms parameters_fit
#print axioms encode
#print axioms encode_injective

end SunDyadicPacking
