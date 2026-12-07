module

prelude
public import GeometricDilation
public import ChargedGeometricCertificate
public import MovingShellTransfer

@[expose] public section
namespace Erdos41.ChargedCubicShell
open RankIntervals GeometricBinLedger
open CubicGeometricCertificate (binWidth noise testNorm)

/-- Charges are linear in bin width and the signal is quadratic in that width. -/
theorem scaledCharge (a J : Nat) (K C : Nat → Nat) :
    ChargedGeometricCertificate.chargeMass J (GeometricDilation.scale a K) C =
      (a:Int)*ChargedGeometricCertificate.chargeMass J K C := by
  unfold ChargedGeometricCertificate.chargeMass
  rw [←FiniteWindowDuality.total_left]
  apply FiniteRankWeightTest.total_congr
  intro j _
  rw [GeometricDilation.bin,Int.mul_assoc]

theorem scaledSignal (a J : Nat) (K G : Nat → Nat) (V : Nat → Nat → Nat)
    (selection : Nat → Nat → Option Nat) :
    ChargedGeometricCertificate.signal J (GeometricDilation.scale a K) V G selection =
      (a:Int)^2*ChargedGeometricCertificate.signal J K V G selection := by
  unfold ChargedGeometricCertificate.signal
  rw [←FiniteWindowDuality.total_left]
  apply FiniteRankWeightTest.total_congr
  intro p _
  rw [GeometricDilation.bin,GeometricDilation.bin]
  simp only [Int.pow_succ]
  ac_rfl

structure Grid where
  J : Nat
  K : Nat → Nat
  C : Nat → Nat
  V : Nat → Nat → Nat
  T : Nat → Nat
  G : Nat → Nat
  selection : Nat → Nat → Option Nat
  H : Nat
  top : Nat
  maxFourth : Nat
  Q : Nat
  testCost : Nat
  lowSignal : Nat
  K_down : ∀j k,j≤k → k≤J → K k≤K j
  G_up : ∀j k,j≤k → k≤J → G j≤G k
  maximum : ∀j,j<J → C j≤maxFourth
  budget : ∀j,j<J → ∀k,k<J → (V j k:Int)^2≤2*((C j:Int)+C k)
  fits : ∀j,j<J → ∀k,k<J → T j+T k≤top
  selected : ∀j,j<J → ∀k,k<J → ∀u,selection j k=some u → u≤J ∧ T j+T k≤T u
  cube : ∀j,(K j)^3=T j
  charge : ChargedGeometricCertificate.chargeMass J K C=(Q:Int)
  norm : testNorm H J T G=(testCost:Int)
  lower : (lowSignal:Int)≤ChargedGeometricCertificate.signal J K V G selection

namespace Grid

def Separates (g : Grid) (p q : Nat) : Prop :=
  p*(GeometricDilation.naturalNoise g.H (g.K 0) g.Q g.maxFourth*g.testCost)<
    q*(g.H*g.lowSignal)^2

private theorem square_mono (x y : Int) (pos : 0≤x) (le : x≤y) : x^2≤y^2 := by
  have b : 0≤y := by omega
  have first := Int.mul_le_mul_of_nonneg_right le pos
  have second := Int.mul_le_mul_of_nonneg_left le b
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using (Int.le_trans first second)

theorem strict (g : Grid) (p q a b : Nat) (apos : 0<a) (bpos : 0<b)
    (qpos : 0<q) (qp : q≤p) (scale : q*b≤p*a^3) (sep : g.Separates p q) :
    noise (b*g.H) (a*g.K 0)
      (ChargedGeometricCertificate.chargeMass g.J (GeometricDilation.scale a g.K) g.C) g.maxFourth *
      testNorm (b*g.H) g.J (GeometricDilation.scale b g.T) g.G <
    ((b*g.H:Int)*ChargedGeometricCertificate.signal g.J (GeometricDilation.scale a g.K) g.V g.G g.selection)^2 := by
  have evaluated := GeometricDilation.numeric g.H (g.K 0) g.Q g.maxFourth g.testCost g.lowSignal a b p q
    apos bpos qpos qp scale sep
  have lift : (GeometricDilation.naturalNoise (b*g.H) (a*g.K 0) (a*g.Q) g.maxFourth*(b*g.testCost):Int)<
      (((b*g.H)*(a^2*g.lowSignal))^2:Int) := by
    have h : ((GeometricDilation.naturalNoise (b*g.H) (a*g.K 0) (a*g.Q) g.maxFourth*(b*g.testCost):Nat):Int)<
        ((((b*g.H)*(a^2*g.lowSignal))^2:Nat):Int) := Int.ofNat_lt.mpr evaluated
    simpa only [cast_pow,cast_mul] using h
  have scaled := Int.mul_le_mul_of_nonneg_left g.lower (Int.sq_nonneg (a:Int))
  have upper := Int.mul_le_mul_of_nonneg_left scaled
    (Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg g.H))
  have final := Int.lt_of_lt_of_le lift (square_mono _ _
    (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg g.H))
      (Int.mul_nonneg (Int.sq_nonneg (a:Int)) (Int.natCast_nonneg g.lowSignal))) upper)
  rw [scaledCharge,g.charge,GeometricDilation.norm,g.norm,scaledSignal]
  rw [GeometricDilation.cast_noise] at final
  simpa only [cast_mul] using final

/-- Every exactly price-scaled copy of the finite rank partition
contains a cubic-price violation. -/
theorem violation (g : Grid) (p q a b : Nat) (apos : 0<a) (bpos : 0<b)
    (qpos : 0<q) (qp : q≤p) (scale : q*b=p*a^3) (sep : g.Separates p q)
    (image : Nat → Nat)
    (inj : ∀i j,a*g.K g.J<i → i≤a*g.K 0 → a*g.K g.J<j → j≤a*g.K 0 → image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,a*g.K g.J<i ∧ i≤a*g.K 0 ∧ image i=x)) :
    ∃i,a*g.K g.J<i ∧ i≤a*g.K 0 ∧ p*i^3<q*image i := by
  let R := GeometricDilation.scale a g.K
  let V := GeometricDilation.scale b g.T
  have downR (j k : Nat) (jk : j≤k) (kj : k≤g.J) : R k≤R j :=
    Nat.mul_le_mul_left a (g.K_down j k jk kj)
  have cover (j : Nat) (hj : j<g.J) (k : Nat) (hk : k<g.J) : V j+V k≤b*g.top := by
    change b*g.T j+b*g.T k≤b*g.top
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left b (g.fits j hj k hk)
  have grid (j : Nat) (hj : j<g.J) (k : Nat) (hk : k<g.J) (u : Nat) (h : g.selection j k=some u) :
      u≤g.J ∧ V j+V k≤V u := by
    have w := g.selected j hj k hk u h
    refine ⟨w.1,?_⟩
    change b*g.T j+b*g.T k≤b*g.T u
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left b w.2
  have covers (j : Nat) (_ : j<g.J) : p*(R j)^3≤q*V j := by
    apply Nat.le_of_eq
    change p*(a*g.K j)^3=q*(b*g.T j)
    rw [Nat.mul_pow,←Nat.mul_assoc,←Nat.mul_assoc,scale,g.cube]
  have forbid := ChargedGeometricCertificate.excludes (b*g.H) g.J (b*g.top) g.maxFourth
    R g.C V V g.G g.V g.selection downR g.G_up g.maximum g.budget cover grid
    (g.strict p q a b apos bpos qpos qp (Nat.le_of_eq scale) sep) image
  exact MovingShellTransfer.violate g.J p q R V qpos downR covers image forbid inj unique

end Grid
end Erdos41.ChargedCubicShell
#print axioms Erdos41.ChargedCubicShell.Grid.strict
#print axioms Erdos41.ChargedCubicShell.Grid.violation
