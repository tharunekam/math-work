module
prelude
public import ChargedCubicShell
public import GeometricSeparation
public import GeometricPriceGrid
public import ChargedDiagonalLedger

@[expose] public section
namespace Erdos41.ParameterizedPairGrid
open GeometricBinPowers GeometricBinLedger

/-- The finite witness data for any price, with the physical, rank and
integer-disk constraints kept separate from the final scalar comparison. -/
structure Data where
  A : Nat
  B : Nat
  J : Nat
  M : Nat
  E : Nat
  D : Nat
  shift : Nat → Nat
  coeff : Nat → Nat × Nat
  positive : 0<B
  ordered : B≤A
  nonempty : 0<J
  room : E≤8*J-8
  smooth : A^3≤B^4
  safe : ∀d≤M,B^(12*shift d)*(A^(12*d)+B^(12*d))≤A^(12*(shift d+d))
  exponents : ∀d≤M,4*d+6*shift d≤E ∧ 2*d+6*shift d≤E
  disk : ∀d≤M,(coeff d).1^2+(coeff d).2^2≤2*D^2

def original (v : Data) := GeometricPriceGrid.make v.A v.B v.J v.M v.E v.shift
  v.ordered v.room v.safe v.exponents

def signal (v : Data) := ChargedDiagonalLedger.diagonalSum v.A v.B v.J v.M v.E v.shift v.coeff

def normalized (v : Data) (p q : Nat) : Prop :=
  p*(v.D^2*v.A^(2*v.E)*(8*v.J*(v.A^4-v.B^4)+16*v.A^4)*
    (v.J*(v.A^12-v.B^12)+2*v.A^12)) < q*((v.A^4-v.B^4)^4*(signal v)^2)

def grid (v : Data) : ChargedCubicShell.Grid where
  J := (original v).J
  K := (original v).K
  C := fun j => v.D^2*((original v).W j)^4
  V := GeometricPairCoefficients.pair v.M (original v).W v.coeff
  T := (original v).T
  G := (original v).G
  selection := (original v).selection
  H := (original v).H
  top := (original v).top
  maxFourth := v.D^2*(original v).maxFourth
  Q := v.D^2*(original v).Q
  testCost := (original v).testCost
  lowSignal := ((v.A^4-v.B^4)^2*monomial v.A v.B (8*v.J-8-v.E) (8*v.J))*signal v
  K_down := (original v).K_down
  G_up := (original v).G_up
  maximum := by
    intro j hj
    have h := (original v).maximum j hj
    rw [←cast_pow] at h
    exact Nat.mul_le_mul_left (v.D^2) (Int.ofNat_le.mp h)
  budget := fun j _ k _ => GeometricPairCoefficients.budget v.M v.D (original v).W
    v.coeff v.disk j k
  fits := (original v).fits
  selected := (original v).selected
  cube := (original v).cube
  charge := by
    simp only [GeometricPairCoefficients.charge_mass,(original v).quartic,cast_mul]
  norm := (original v).norm
  lower := ChargedDiagonalLedger.signal_lower v.A v.B v.J v.M v.E v.shift v.coeff
    v.room v.exponents

theorem separates (v : Data) (p q : Nat) (numeric : normalized v p q) :
    (grid v).Separates p q :=
  GeometricSeparation.sufficient v.A v.B v.J v.E v.D (signal v) p q
    v.positive v.ordered v.nonempty v.room v.smooth numeric

theorem cofinal (v : Data) (p q : Nat) (qpos : 0<q) (qp : q≤p)
    (numeric : normalized v p q) (f : Nat → Nat) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃j,n<j ∧ p*(j+1)^3<q*f j := by
  let g := grid v
  have bottom : 0<g.K g.J := by
    change 0<down v.A v.B v.J 4 v.J
    unfold down monomial
    exact Nat.mul_pos (Nat.pow_pos (Nat.lt_of_lt_of_le v.positive v.ordered)) (Nat.pow_pos v.positive)
  apply MovingShellTransfer.cofinal p q (fun t => q*t*g.K g.J) (fun t => q*t*g.K 0)
    _ _ f inj unique n
  · intro m
    have h := Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt qpos)
    have k := Nat.mul_le_mul_left (q*(m+2)) (Nat.succ_le_of_lt bottom)
    simp only [Nat.one_mul,Nat.mul_one] at h k
    omega
  · intro t ht a localInj localUnique
    have pp := Nat.lt_of_lt_of_le qpos qp
    have scale : q*(p*q^2*t^3)=p*(q*t)^3 := by
      simp only [Nat.mul_pow,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc,
        Nat.mul_comm,Nat.mul_left_comm]
    exact g.violation p q (q*t) (p*q^2*t^3) (Nat.mul_pos qpos ht)
      (Nat.mul_pos (Nat.mul_pos pp (Nat.pow_pos qpos)) (Nat.pow_pos ht)) qpos qp scale
      (separates v p q numeric) a localInj localUnique

end Erdos41.ParameterizedPairGrid
#print axioms Erdos41.ParameterizedPairGrid.separates
#print axioms Erdos41.ParameterizedPairGrid.cofinal
