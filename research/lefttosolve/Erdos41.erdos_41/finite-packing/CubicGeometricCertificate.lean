module

prelude
public import RankIntervals

@[expose] public section
namespace Erdos41.CubicGeometricCertificate
open IntegerHistogram PrimitiveQuarticMass WindowEnergyExpansion
open FiniteRankWeightTest FiniteTestHistogram RankIntervals

/-- The width of a rank bin and the value of a selected pair test are
integer data. A missing test entry has height zero. -/
def binWidth (K : Nat → Nat) (j : Nat) : Int := ((K j-K (j+1):Nat):Int)

def entry (G : Nat → Nat) (which : Nat → Nat → Option Nat) (j k : Nat) : Nat :=
  match which j k with
  | none => 0
  | some u => G u

def signal (J : Nat) (K W G : Nat → Nat) (which : Nat → Nat → Option Nat) : Int :=
  total (fun p : Nat × Nat => binWidth K p.1*binWidth K p.2*
    (((W p.1:Int)^2+(W p.2:Int)^2)*(entry G which p.1 p.2:Int)))
    (pairs (List.range J) (List.range J))

def quartic (J : Nat) (K W : Nat → Nat) : Int :=
  total (fun j => binWidth K j*(W j:Int)^4) (List.range J)

def noise (H N : Nat) (Q : Int) (M : Nat) : Int :=
  ((H*H:Nat):Int)*(8*Q)+(((4*N^3:Nat):Int)*(4*(M:Int)))*(H:Int)

def testNorm (H J : Nat) (T G : Nat → Nat) : Int :=
  total (fun c => (width c:Int)*(c.height:Int)^2) (cells T G H J)

private theorem nonnegative {α : Type} (xs : List α) (f : α → Int)
    (hf : ∀x∈xs,0≤f x) : 0≤total f xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have a := hf x (by simp)
    have b := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    exact Int.add_nonneg a b

private theorem fourth (n : Nat) : 0≤(n:Int)^4 := by
  have h : (n:Int)^4=((n:Int)^2)^2 := by grind
  rw [h]
  exact Int.sq_nonneg _

/-- A bin certificate imposes a necessary, completely numerical condition
on any B₃ row whose occupied ranks meet the specified caps. Endpoints,
weights, cell heights, and the chosen test levels are arbitrary naturals. -/
theorem necessary (H J top M : Nat) (K W cap T G : Nat → Nat)
    (which : Nat → Nat → Option Nat)
    (decreasing : ∀a b : Nat,a≤b → b≤J → K b≤K a)
    (increasing : ∀a b : Nat,a≤b → b≤J → G a≤G b)
    (maximum : ∀j<J,(W j:Int)^4≤M)
    (fits : ∀j<J,∀k<J,cap j+cap k≤top)
    (admissible : ∀j<J,∀k<J,∀u,which j k=some u → u≤J ∧ cap j+cap k≤T u)
    (image : Nat → Nat)
    (inj : ∀i∈ranks K J,∀j∈ranks K J,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => x∈(ranks K J).map image))
    (bounded : ∀j<J,∀i∈members K j,image i≤cap j) :
    ((H:Int)*signal J K W G which)^2≤noise H (K 0) (quartic J K W) M*testNorm H J T G := by
  let cs := cells T G H J
  let g := fun t : Int => (level cs t:Int)
  have low (j k : Nat) (hj : j<J) (hk : k<J) (t : Int)
      (lo : 1-(H:Int)≤t) (hi : t≤(cap j:Int)+cap k) :
      (entry G which j k:Int)≤g t := by
    cases h : which j k with
    | none => simp [entry,h,g]
    | some u =>
      obtain ⟨uj,fit⟩ := admissible j hj k hk u h
      have sh := test_lower T G H J u uj increasing t (by omega) (by omega)
      change (entry G which j k:Int)≤(level cs t:Int)
      rw [entry,h]
      change (G u:Int)≤(level (cells T G H J) t:Int)
      omega
  have siteCap (i : Nat) (hi : i∈ranks K J) : image i≤cap (label K J i) := by
    obtain ⟨j,hj,has⟩ := List.mem_flatMap.mp hi
    rw [label_correct K J decreasing j hj i has]
    exact bounded j (List.mem_range.mp hj) i has
  have h := CubicRankBins.necessary (List.range J) (members K) (label K J)
    (label_correct K J decreasing) (rank_distinct K J decreasing) image inj unique
    (fun j => (W j:Int)) (M:Int) (Int.natCast_nonneg _)
    (fun j hj => maximum j (List.mem_range.mp hj)) cap siteCap H top
    (fun j hj k hk => fits j (List.mem_range.mp hj) k (List.mem_range.mp hk)) g
    (fun j k => (entry G which j k:Int)) (fun _ _ _ _ => Int.natCast_nonneg _)
    (fun j hj k hk => low j k (List.mem_range.mp hj) (List.mem_range.mp hk))
  simp only [RankIntervals.length] at h
  change ((H:Int)*signal J K W G which)^2≤
    noise H (ranks K J).length (quartic J K W) M *
    total (fun t => (level cs t:Int)^2) (centers H top) at h
  have norm := FiniteTestHistogram.norm cs (centers H top) (centers_distinct H top)
  have posQ : 0≤quartic J K W := by
    apply nonnegative
    intro j _
    exact Int.mul_nonneg (Int.natCast_nonneg _) (fourth (W j))
  have posNoise (n : Nat) : 0≤noise H n (quartic J K W) M := by
    apply Int.add_nonneg
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (by decide) posQ)
    · exact Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _)
        (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))) (Int.natCast_nonneg _)
  have size := size_le K J decreasing
  have cubes : (ranks K J).length^3≤(K 0)^3 := by
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul size size) size
  have coef : ((4*(ranks K J).length^3:Nat):Int)≤((4*(K 0)^3:Nat):Int) := by omega
  have mono : noise H (ranks K J).length (quartic J K W) M≤noise H (K 0) (quartic J K W) M := by
    have a := Int.mul_le_mul_of_nonneg_right coef
      (Int.mul_nonneg (by decide : (0:Int)≤4) (Int.natCast_nonneg M))
    have b := Int.mul_le_mul_of_nonneg_right a (Int.natCast_nonneg H)
    unfold noise
    omega
  have posNorm : 0≤testNorm H J T G := by
    apply nonnegative
    intro c _
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.sq_nonneg _)
  exact Int.le_trans h (Int.le_trans
    (Int.mul_le_mul_of_nonneg_left norm (posNoise _))
    (Int.mul_le_mul_of_nonneg_right mono posNorm))

/-- A strict separation on the numerical table rules out all rows meeting
its cap. The premise contains no unknown B₃ sites or physical centers. -/
theorem excludes (H J top M : Nat) (K W cap T G : Nat → Nat)
    (which : Nat → Nat → Option Nat)
    (decreasing : ∀a b : Nat,a≤b → b≤J → K b≤K a)
    (increasing : ∀a b : Nat,a≤b → b≤J → G a≤G b)
    (maximum : ∀j<J,(W j:Int)^4≤M)
    (fits : ∀j<J,∀k<J,cap j+cap k≤top)
    (admissible : ∀j<J,∀k<J,∀u,which j k=some u → u≤J ∧ cap j+cap k≤T u)
    (strict : noise H (K 0) (quartic J K W) M*testNorm H J T G <
      ((H:Int)*signal J K W G which)^2)
    (image : Nat → Nat)
    (inj : ∀i∈ranks K J,∀j∈ranks K J,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => x∈(ranks K J).map image)) :
    ¬(∀j<J,∀i∈members K j,image i≤cap j) := by
  intro meets
  have h := necessary H J top M K W cap T G which decreasing increasing maximum fits
    admissible image inj unique meets
  omega

end Erdos41.CubicGeometricCertificate
#print axioms Erdos41.CubicGeometricCertificate.necessary
#print axioms Erdos41.CubicGeometricCertificate.excludes
