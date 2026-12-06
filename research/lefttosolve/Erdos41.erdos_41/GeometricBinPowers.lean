module

prelude
public import Init
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.GeometricBinPowers

/-- Two independent base powers. Keeping both integer factors avoids
rational weights and division in comparisons. -/
def monomial (A B x y : Nat) : Nat := A^x*B^y

private theorem equal {A B x y z t : Nat} (hx : x=z) (hy : y=t) :
    monomial A B x y=monomial A B z t := by
  cases hx
  cases hy
  rfl

theorem product (A B x y z t : Nat) :
    monomial A B x y*monomial A B z t=monomial A B (x+z) (y+t) := by
  simp only [monomial,Nat.pow_add]
  ac_rfl

theorem power (A B x y r : Nat) :
    (monomial A B x y)^r=monomial A B (x*r) (y*r) := by
  simp only [monomial,Nat.mul_pow,Nat.pow_mul]

def down (A B J e j : Nat) := monomial A B (e*(J-j)) (e*j)
def up (A B J e j : Nat) := monomial A B (e*j) (e*(J-j))

theorem split (A B J e j k : Nat) (jk : j≤k) (kj : k≤J) :
    down A B J e j = monomial A B (e*(J-k)) (e*j)*A^(e*(k-j)) ∧
    down A B J e k = monomial A B (e*(J-k)) (e*j)*B^(e*(k-j)) := by
  have x : e*(J-j)=e*(J-k)+e*(k-j) := by
    rw [←Nat.mul_add,show J-k+(k-j)=J-j by omega]
  have y : e*k=e*j+e*(k-j) := by
    rw [←Nat.mul_add,show j+(k-j)=k by omega]
  constructor
  · unfold down monomial
    rw [x,Nat.pow_add]
    ac_rfl
  · unfold down monomial
    rw [y,Nat.pow_add]
    ac_rfl

theorem decreasing (A B J e : Nat) (base : B≤A) (j k : Nat) (jk : j≤k) (kj : k≤J) :
    down A B J e k≤down A B J e j := by
  obtain ⟨lo,hi⟩ := split A B J e j k jk kj
  rw [lo,hi]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)

theorem increasing (A B J e : Nat) (base : B≤A) (j k : Nat) (jk : j≤k) (kj : k≤J) :
    up A B J e j≤up A B J e k := by
  obtain ⟨lo,hi⟩ := split B A J e j k jk kj
  have h : down B A J e j≤down B A J e k := by
    rw [lo,hi]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)
  simpa only [up,down,monomial,Nat.mul_comm] using h

theorem width (A B J e j : Nat) (hj : j<J) :
    down A B J e j-down A B J e (j+1)=
      (A^e-B^e)*monomial A B (e*(J-(j+1))) (e*j) := by
  obtain ⟨lo,hi⟩ := split A B J e j (j+1) (by omega) (by omega)
  rw [lo,hi,show j+1-j=1 by omega,Nat.mul_one,←Nat.mul_sub_left_distrib,Nat.mul_comm]

theorem cube (A B J j : Nat) : (down A B J 4 j)^3=down A B J 12 j := by
  unfold down
  rw [power]
  apply equal <;> omega

/-- All quartic rank-weight contributions are identical once multiplied
by their exact bin widths. -/
theorem quartic (A B J j : Nat) (hj : j<J) :
    (down A B J 4 j-down A B J 4 (j+1))*(up A B J 1 j)^4 =
      (A^4-B^4)*monomial A B (4*(J-1)) (4*J) := by
  rw [width A B J 4 j hj]
  unfold up
  rw [power,Nat.mul_assoc,product]
  apply congrArg (fun z => (A^4-B^4)*z)
  apply equal <;> omega

/-- All ordinary test-bin contributions have a common squared weight;
the deepest interval is handled separately. -/
theorem testSquare (A B J j : Nat) (hj : j<J) :
    (down A B J 12 j-down A B J 12 (j+1))*(up A B J 6 j)^2 =
      (A^12-B^12)*monomial A B (12*(J-1)) (12*J) := by
  rw [width A B J 12 j hj]
  unfold up
  rw [power,Nat.mul_assoc,product]
  apply congrArg (fun z => (A^12-B^12)*z)
  apply equal <;> omega

theorem plateau (A B J : Nat) :
    (2*down A B J 12 J)*(up A B J 6 J)^2 = 2*monomial A B (12*J) (12*J) := by
  unfold down up
  rw [power,Nat.mul_assoc,product]
  apply congrArg (fun z => 2*z)
  apply equal <;> omega

/-- Each ordered pair-bin contribution depends only on the diagonal offset
and the test shift. The first monomial uses the weight of the left bin,
the second the weight of the right bin. -/
theorem diagonal (A B J j d s : Nat) (safe : s≤j) (inside : j+d<J) :
    (down A B J 4 j-down A B J 4 (j+1))*
      (down A B J 4 (j+d)-down A B J 4 (j+d+1))*
      (((up A B J 1 j)^2+(up A B J 1 (j+d))^2)*up A B J 6 (j-s)) =
    (A^4-B^4)^2*
      (monomial A B (8*J-8-(4*d+6*s)) (8*J+(4*d+6*s))+
        monomial A B (8*J-8-(2*d+6*s)) (8*J+(2*d+6*s))) := by
  rw [width A B J 4 j (by omega),width A B J 4 (j+d) inside]
  let x := monomial A B (4*(J-(j+1))) (4*j)
  let y := monomial A B (4*(J-(j+d+1))) (4*(j+d))
  let v := up A B J 1 j
  let w := up A B J 1 (j+d)
  let g := up A B J 6 (j-s)
  have first : x*y*v^2*g = monomial A B (8*J-8-(4*d+6*s)) (8*J+(4*d+6*s)) := by
    unfold x y v g up
    rw [power,product,product,product]
    apply equal <;> omega
  have second : x*y*w^2*g = monomial A B (8*J-8-(2*d+6*s)) (8*J+(2*d+6*s)) := by
    unfold x y w g up
    rw [power,product,product,product]
    apply equal <;> omega
  rw [←first,←second]
  change ((A^4-B^4)*x)*((A^4-B^4)*y)*((v^2+w^2)*g)=_
  grind

/-- Factorization extracting the common terminal denominator exponent. -/
theorem scaled (A B J E z : Nat) (zE : z≤E) (budget : E≤8*J-8) :
    monomial A B (8*J-8-z) (8*J+z)=
      monomial A B (8*J-8-E) (8*J)*(B^z*A^(E-z)) := by
  have eq : B^z*A^(E-z)=monomial A B (E-z) z := Nat.mul_comm _ _
  rw [eq,product]
  apply equal <;> omega

/-- The scalar shift comparison controls every pair in the corresponding
physical cubic bins after factoring out a common positive monomial. -/
theorem capPair (A B J j d s : Nat) (left : s≤j) (right : j+d≤J)
    (safe : B^(12*s)*(A^(12*d)+B^(12*d))≤A^(12*(s+d))) :
    down A B J 12 j+down A B J 12 (j+d)≤down A B J 12 (j-s) := by
  let common := monomial A B (12*(J-(j+d))) (12*(j-s))
  have first : down A B J 12 j=common*monomial A B (12*d) (12*s) := by
    unfold down common
    rw [product]
    apply equal <;> omega
  have second : down A B J 12 (j+d)=common*monomial A B 0 (12*(s+d)) := by
    unfold down common
    rw [product]
    apply equal <;> omega
  have last : down A B J 12 (j-s)=common*monomial A B (12*(s+d)) 0 := by
    unfold down common
    rw [product]
    apply equal <;> omega
  rw [first,second,last,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  have y : 12*(s+d)=12*s+12*d := by omega
  simpa only [monomial,Nat.pow_zero,Nat.one_mul,Nat.mul_one,y,Nat.pow_add,Nat.mul_add,Nat.add_mul,
    Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using safe

/-- The smoothing length pays for the exceptional shared-coordinate term. -/
theorem smoothing (A B J : Nat) (base : A^3≤B^4) :
    (A^(4*J))^2*A^(4*J)≤B^(12*J)*B^(4*J) := by
  have step := Nat.pow_le_pow_left base (4*J)
  rw [←Nat.pow_mul,←Nat.pow_mul] at step
  rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  have x : (4*J)*2+4*J=3*(4*J) := by omega
  have y : 12*J+4*J=4*(4*J) := by omega
  simpa only [x,y] using step

def geometricLevel (_J : Nat) (shift : Nat → Nat) (M j k : Nat) : Option Nat :=
  let d := (j-k)+(k-j)
  let m := min j k
  if d≤M ∧ shift d≤m then some (m-shift d) else none

theorem level_forward (J M j d : Nat) (s : Nat → Nat) (dm : d≤M) (sj : s d≤j) :
    geometricLevel J s M j (j+d)=some (j-s d) := by
  have h : (j-(j+d))+((j+d)-j)=d := by omega
  simp only [geometricLevel,h,Nat.min_eq_left (by omega : j≤j+d),if_pos (show d≤M ∧ s d≤j from ⟨dm,sj⟩)]

theorem level_backward (J M j d : Nat) (s : Nat → Nat) (dm : d≤M) (sj : s d≤j) :
    geometricLevel J s M (j+d) j=some (j-s d) := by
  have h : ((j+d)-j)+(j-(j+d))=d := by omega
  simp only [geometricLevel,h,Nat.min_eq_right (by omega : j≤j+d),if_pos (show d≤M ∧ s d≤j from ⟨dm,sj⟩)]

/-- Both orientations of every selected diagonal use precisely the
corresponding covered test level. -/
theorem level_admissible (A B J M : Nat) (s : Nat → Nat)
    (safe : ∀d≤M,B^(12*s d)*(A^(12*d)+B^(12*d))≤A^(12*(s d+d)))
    (j k : Nat) (hj : j<J) (hk : k<J) (u : Nat)
    (selected : geometricLevel J s M j k=some u) :
    u≤J ∧ down A B J 12 j+down A B J 12 k≤down A B J 12 u := by
  let d := (j-k)+(k-j)
  let m := min j k
  change (if d≤M ∧ s d≤m then some (m-s d) else none)=some u at selected
  split at selected
  next h =>
    have equality := Option.some.inj selected
    have dm := h.1
    have sm := h.2
    have alternatives : (m=j ∧ m+d=k) ∨ (m=k ∧ m+d=j) := by
      rcases Nat.le_total j k with jk|kj
      · refine Or.inl ⟨Nat.min_eq_left jk,?_⟩
        change min j k+((j-k)+(k-j))=k
        rw [Nat.min_eq_left jk,Nat.sub_eq_zero_of_le jk,Nat.zero_add]
        omega
      · refine Or.inr ⟨Nat.min_eq_right kj,?_⟩
        change min j k+((j-k)+(k-j))=j
        rw [Nat.min_eq_right kj,Nat.sub_eq_zero_of_le kj,Nat.add_zero]
        omega
    rcases alternatives with ⟨p,q⟩ | ⟨p,q⟩
    · have c := capPair A B J m d (s d) sm (by omega) (safe d dm)
      rw [equality,q,p] at c
      exact ⟨by omega,c⟩
    · have c := capPair A B J m d (s d) sm (by omega) (safe d dm)
      rw [equality,q,p] at c
      exact ⟨by omega,by simpa only [Nat.add_comm] using c⟩
  next h => contradiction

end Erdos41.GeometricBinPowers
#print axioms Erdos41.GeometricBinPowers.decreasing
#print axioms Erdos41.GeometricBinPowers.increasing
#print axioms Erdos41.GeometricBinPowers.quartic
#print axioms Erdos41.GeometricBinPowers.testSquare
#print axioms Erdos41.GeometricBinPowers.diagonal
#print axioms Erdos41.GeometricBinPowers.scaled
#print axioms Erdos41.GeometricBinPowers.smoothing
#print axioms Erdos41.GeometricBinPowers.level_admissible
