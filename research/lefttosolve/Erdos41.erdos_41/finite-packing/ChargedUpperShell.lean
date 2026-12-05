module

prelude
public import ChargedCubicShell

@[expose] public section
namespace Erdos41.ChargedUpperShell
open IntegerHistogram RankIntervals GeometricBinLedger
open CubicGeometricCertificate (noise testNorm)

private theorem total_nonnegative {α : Type} (xs : List α) (f : α → Int) (pos : ∀x,0≤f x) :
    0≤total f xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih => exact Int.add_nonneg (pos x) ih

structure UpperGrid where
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
  cubeCap : ∀j,(K j)^3≤T j
  charge : ChargedGeometricCertificate.chargeMass J K C≤(Q:Int)
  norm : testNorm H J T G≤(testCost:Int)
  lower : (lowSignal:Int)≤ChargedGeometricCertificate.signal J K V G selection

namespace UpperGrid

def Separates (g : UpperGrid) (p q : Nat) : Prop :=
  p*(GeometricDilation.naturalNoise g.H (g.K 0) g.Q g.maxFourth*g.testCost)<
    q*(g.H*g.lowSignal)^2

private theorem square_mono (x y : Int) (pos : 0≤x) (le : x≤y) : x^2≤y^2 := by
  have b : 0≤y := by omega
  have first := Int.mul_le_mul_of_nonneg_right le pos
  have second := Int.mul_le_mul_of_nonneg_left le b
  simp only [Int.pow_succ,Int.pow_one]
  exact Int.le_trans first second

theorem strict (g : UpperGrid) (p q a b : Nat) (apos : 0<a) (bpos : 0<b)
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
    (Int.mul_nonneg (Int.ofNat_zero_le b) (Int.ofNat_zero_le g.H))
  have final := Int.lt_of_lt_of_le lift (square_mono _ _
    (Int.mul_nonneg (Int.mul_nonneg (Int.ofNat_zero_le b) (Int.ofNat_zero_le g.H))
      (Int.mul_nonneg (Int.sq_nonneg (a:Int)) (Int.ofNat_zero_le g.lowSignal))) upper)
  have scaledQ : ChargedGeometricCertificate.chargeMass g.J (GeometricDilation.scale a g.K) g.C≤
      ((a*g.Q:Nat):Int) := by
    rw [ChargedCubicShell.scaledCharge,cast_mul]
    exact Int.mul_le_mul_of_nonneg_left g.charge (Int.ofNat_zero_le a)
  have scaledC : testNorm (b*g.H) g.J (GeometricDilation.scale b g.T) g.G≤((b*g.testCost:Nat):Int) := by
    rw [GeometricDilation.norm,cast_mul]
    exact Int.mul_le_mul_of_nonneg_left g.norm (Int.ofNat_zero_le b)
  have positiveNorm : 0≤testNorm (b*g.H) g.J (GeometricDilation.scale b g.T) g.G := by
    unfold testNorm
    apply total_nonnegative
    intro c
    exact Int.mul_nonneg (Int.ofNat_zero_le _) (Int.sq_nonneg _)
  have upperNoise : noise (b*g.H) (a*g.K 0)
      (ChargedGeometricCertificate.chargeMass g.J (GeometricDilation.scale a g.K) g.C) g.maxFourth≤
      (GeometricDilation.naturalNoise (b*g.H) (a*g.K 0) (a*g.Q) g.maxFourth:Int) := by
    rw [GeometricDilation.cast_noise]
    unfold noise
    apply Int.add_le_add_right
    exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left scaledQ (by decide))
      (Int.ofNat_zero_le _)
  have product := Int.le_trans (Int.mul_le_mul_of_nonneg_right upperNoise positiveNorm)
    (Int.mul_le_mul_of_nonneg_left scaledC (Int.ofNat_zero_le _))
  rw [ChargedCubicShell.scaledSignal]
  exact Int.lt_of_le_of_lt product (by simpa only [cast_mul] using final)

/-- Every exactly price-scaled copy of the finite rank partition
contains a cubic-price violation. -/
theorem violation (g : UpperGrid) (p q a b : Nat) (apos : 0<a) (bpos : 0<b)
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
    change p*(a*g.K j)^3≤q*(b*g.T j)
    rw [Nat.mul_pow,←Nat.mul_assoc,←Nat.mul_assoc,scale]
    exact Nat.mul_le_mul_left (p*a^3) (g.cubeCap j)
  have forbid := ChargedGeometricCertificate.excludes (b*g.H) g.J (b*g.top) g.maxFourth
    R g.C V V g.G g.V g.selection downR g.G_up g.maximum g.budget cover grid
    (g.strict p q a b apos bpos qpos qp (Nat.le_of_eq scale) sep) image
  exact MovingShellTransfer.violate g.J p q R V qpos downR covers image forbid inj unique

end UpperGrid
end Erdos41.ChargedUpperShell
#print axioms Erdos41.ChargedUpperShell.UpperGrid.strict
#print axioms Erdos41.ChargedUpperShell.UpperGrid.violation
