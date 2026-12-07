module

prelude
public import GeometricDilation
public import GeometricBinLedger

@[expose] public section
namespace Erdos41.RationalCubicShell
open RankIntervals CubicGeometricCertificate GeometricBinPowers GeometricBinLedger

/-- A finite rank partition, with values and test levels, together with
closed upper budgets and a lower bound for its weighted signal. -/
structure Grid where
  J : Nat
  K : Nat → Nat
  W : Nat → Nat
  T : Nat → Nat
  rankCap : Nat → Nat := T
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
  maximum : ∀j,j<J → (W j:Int)^4≤(maxFourth:Int)
  fits : ∀j,j<J → ∀k,k<J → rankCap j+rankCap k≤top
  selected : ∀j,j<J → ∀k,k<J → ∀u,selection j k=some u → u≤J ∧ rankCap j+rankCap k≤T u
  cube : ∀j,(K j)^3=rankCap j
  quartic : CubicGeometricCertificate.quartic J K W=(Q:Int)
  norm : testNorm H J T G=(testCost:Int)
  lower : (lowSignal:Int)≤signal J K W G selection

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
      (CubicGeometricCertificate.quartic g.J (GeometricDilation.scale a g.K) g.W) g.maxFourth *
      testNorm (b*g.H) g.J (GeometricDilation.scale b g.T) g.G <
    ((b*g.H:Int)*signal g.J (GeometricDilation.scale a g.K) g.W g.G g.selection)^2 := by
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
  rw [GeometricDilation.quartic,g.quartic,GeometricDilation.norm,g.norm,GeometricDilation.signal]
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
  let C := GeometricDilation.scale b g.rankCap
  have downR (j k : Nat) (jk : j≤k) (kj : k≤g.J) : R k≤R j :=
    Nat.mul_le_mul_left a (g.K_down j k jk kj)
  have cover (j : Nat) (hj : j<g.J) (k : Nat) (hk : k<g.J) : C j+C k≤b*g.top := by
    change b*g.rankCap j+b*g.rankCap k≤b*g.top
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left b (g.fits j hj k hk)
  have grid (j : Nat) (hj : j<g.J) (k : Nat) (hk : k<g.J) (u : Nat) (h : g.selection j k=some u) :
      u≤g.J ∧ C j+C k≤V u := by
    have w := g.selected j hj k hk u h
    refine ⟨w.1,?_⟩
    change b*g.rankCap j+b*g.rankCap k≤b*g.T u
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left b w.2
  have limits (i j : Nat) (hj : j<g.J) (hi : i∈members R j) : R g.J<i ∧ i≤R 0 := by
    obtain ⟨l,r⟩ := (RankIntervals.mem R j i).mp hi
    have floor := downR (j+1) g.J (by omega) (Nat.le_refl _)
    have ceiling := downR 0 j (Nat.zero_le _) (by omega)
    omega
  have whole (i : Nat) (hi : i∈ranks R g.J) : R g.J<i ∧ i≤R 0 := by
    obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp hi
    exact limits i j (List.mem_range.mp hj) mem
  have site (x : Nat) (hx : x∈(ranks R g.J).map image) : ∃i,R g.J<i ∧ i≤R 0 ∧ image i=x := by
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hx
    exact ⟨i,(whole i hi).1,(whole i hi).2,eq⟩
  have U : ListTripleBridge.Unique (fun x => x∈(ranks R g.J).map image) := by
    intro left right hl hr n m eq
    exact unique left right (fun x h => site x (hl x h)) (fun x h => site x (hr x h)) n m eq
  have forbidden := CubicGeometricCertificate.excludes (b*g.H) g.J (b*g.top) g.maxFourth R g.W C V g.G g.selection
    downR g.G_up g.maximum cover grid (g.strict p q a b apos bpos qpos qp (Nat.le_of_eq scale) sep) image
    (fun i hi k hk => inj i k (whole i hi).1 (whole i hi).2 (whole k hk).1 (whole k hk).2) U
  apply Classical.byContradiction
  intro no
  apply forbidden
  intro j hj i hi
  obtain ⟨left,right⟩ := limits i j hj hi
  have cap : q*image i≤p*i^3 := by
    by_cases w : q*image i≤p*i^3
    · exact w
    · exact False.elim (no ⟨i,left,right,by omega⟩)
  have rank := (RankIntervals.mem R j i).mp hi
  have toCube := Nat.mul_le_mul_left p (Nat.pow_le_pow_left rank.2 3)
  have eq : p*(R j)^3=q*C j := by
    change p*(a*g.K j)^3=q*(b*g.rankCap j)
    rw [Nat.mul_pow,←Nat.mul_assoc,←Nat.mul_assoc,scale,g.cube]
  rw [eq] at toCube
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans cap toCube) qpos

/-- Every sufficiently late starting rank admits a strict violation.
The input row uses zero-based ranks, as in the upstream prefix type. -/
theorem cofinal (g : Grid) (p q : Nat) (qpos : 0<q) (qp : q≤p) (base : 0<g.K g.J)
    (sep : g.Separates p q) (f : Nat → Nat) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃j,n<j ∧ p*(j+1)^3<q*f j := by
  let t := n+2
  let a := q*t
  let b := p*q^2*t^3
  have tp : 0<t := by unfold t; omega
  have apos : 0<a := Nat.mul_pos qpos tp
  have bpos : 0<b := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos qpos)) (Nat.pow_pos tp)
  have scale : q*b=p*a^3 := by unfold a b; grind
  have rank : n+1<a*g.K g.J := by
    have first := Nat.mul_le_mul_right t (Nat.succ_le_of_lt qpos)
    simp only [Nat.one_mul] at first
    have second := Nat.mul_le_mul_left a (Nat.succ_le_of_lt base)
    simp only [Nat.mul_one] at second
    change t≤a at first
    unfold t at first
    omega
  let h (i : Nat) := f (i-1)
  have localI (i j : Nat) (il : a*g.K g.J<i) (_ : i≤a*g.K 0)
      (jl : a*g.K g.J<j) (_ : j≤a*g.K 0) (eq : h i=h j) : i=j := by
    have k : i-1=j-1 := inj _ _ eq
    omega
  have localB : ListTripleBridge.Unique (fun x => ∃i,a*g.K g.J<i ∧ i≤a*g.K 0 ∧ h i=x) := by
    intro left right hl hr nl nr eq
    apply unique left right _ _ nl nr eq
    · intro x hx
      obtain ⟨i,_,_,e⟩ := hl x hx
      exact ⟨i-1,e⟩
    · intro x hx
      obtain ⟨i,_,_,e⟩ := hr x hx
      exact ⟨i-1,e⟩
  obtain ⟨i,lo,_,bad⟩ := g.violation p q a b apos bpos qpos qp scale sep h localI localB
  refine ⟨i-1,by omega,?_⟩
  rw [show i-1+1=i by omega]
  exact bad

end Grid
end Erdos41.RationalCubicShell
#print axioms Erdos41.RationalCubicShell.Grid.strict
#print axioms Erdos41.RationalCubicShell.Grid.violation
#print axioms Erdos41.RationalCubicShell.Grid.cofinal
