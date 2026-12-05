import WeightedRingSpectrum
import PhysicalChordSpectra
import RegularChordRealParts
import RegularRootInjectivity

namespace Erdos132.IndexedRingWeights

open Finset
open Erdos132.RegularRingCross (Model)
open Erdos132.RegularRingCoordinates (rootValue)
open Erdos132.RegularChordOrder (phase sqChord)
open Erdos132.WeightedRingSpectrum (crossSquare internalSquare)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

attribute [local instance] Erdos132.RegularRingCoordinates.rootsFintype

noncomputable def internalSectors (n : ℕ) (r value : ℝ) : ℕ :=
  ((univ : Finset (Fin n)).filter (fun k => k.val ≠ 0 ∧ sqChord n 0 r r k.val = value)).card

noncomputable def crossSectors (n p : ℕ) (r s value : ℝ) : ℕ :=
  ((univ : Finset (Fin n)).filter (fun k => sqChord n p r s k.val = value)).card

private theorem root_injective (n : ℕ) : Function.Injective (rootValue (n := n)) := by
  intro u v e
  exact Subtype.ext (Units.ext e)

private theorem internal_formula (n : ℕ) (r : ℝ) (j : Fin n) :
    (r*‖phase n 0 j.val-1‖)^2 = sqChord n 0 r r j.val := by
  have h := Erdos132.RegularChordOrder.coordinate_square n 0 j.val r r
  rw [mul_pow,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
  linear_combination h

private theorem cross_formula (P : Model) (n p : ℕ) (j : Fin n) :
    ‖P.base‖^2 * Erdos132.RingPhase.chordSq P.ratio (phase n p j.val) =
      sqChord n p ‖P.outerScale‖ ‖P.base‖ j.val := by
  rw [Erdos132.PhysicalChordSpectra.outer_radius]
  have h := Erdos132.RegularChordOrder.coordinate_square n p j.val (‖P.base‖*P.ratio) ‖P.base‖
  unfold Erdos132.RingPhase.chordSq
  linear_combination h

/-- The deleted-identity root histogram is the histogram of the nonzero
residues of the internal angular progression. -/
theorem internal_reindex (n : ℕ) [NeZero n] (a : ℂ) (w : ℝ) :
    (((univ : Finset (rootsOfUnity n ℂ)).erase 1).filter (fun u => internalSquare a u = w)).card =
      internalSectors n ‖a‖ w := by
  classical
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let pred (z : ℂ) := z ≠ 1 ∧ (‖a‖*‖z-1‖)^2 = w
  let v (j : Fin n) := phase n 0 j.val
  have cover : Set.range (rootValue (n := n)) = Set.range v :=
    Erdos132.RegularRootParameters.root_value_range hn
  have inj : Function.Injective v :=
    Erdos132.RegularRootParameters.direction_injective hn (p := 0) (by decide)
  have left : ((univ : Finset (rootsOfUnity n ℂ)).erase 1).filter (fun u => internalSquare a u = w) =
      univ.filter (fun u => pred (rootValue u)) := by
    ext u
    simp only [mem_filter,mem_erase,mem_univ,and_true,true_and]
    have one : rootValue u = 1 ↔ u=1 := ⟨fun h => root_injective n (show rootValue u=rootValue 1 from h),
      fun h => (congrArg (rootValue (n := n)) h).trans rfl⟩
    change (u ≠ 1 ∧ internalSquare a u=w) ↔ (rootValue u ≠ 1 ∧ internalSquare a u=w)
    rw [one]
  have right : (univ : Finset (Fin n)).filter (fun k => pred (v k)) =
      univ.filter (fun k => k.val ≠ 0 ∧ sqChord n 0 ‖a‖ ‖a‖ k.val = w) := by
    ext k
    simp only [mem_filter,mem_univ,true_and]
    change (phase n 0 k.val ≠ 1 ∧ (‖a‖*‖phase n 0 k.val-1‖)^2 = w) ↔ _
    have one : phase n 0 k.val = 1 ↔ k.val=0 := Erdos132.RegularRootParameters.direction_zero_eq_one hn k
    rw [one,internal_formula]
  unfold internalSectors
  rw [left,←right]
  exact Erdos132.RingDirectionWeights.reindex _ _ (root_injective n) inj cover pred

/-- With an aligned or half-step coset, every indexed cross sector has the
corresponding explicit cosine-law value. -/
theorem cross_reindex (P : Model) (n p : ℕ) [NeZero n] (hp : p ≤ 1) (w : ℝ)
    (cover : Set.range (fun u : rootsOfUnity n ℂ => P.phase*rootValue u) =
      Set.range (fun j : Fin n => phase n p j.val)) :
    ((univ : Finset (rootsOfUnity n ℂ)).filter (fun u => crossSquare P u=w)).card =
      crossSectors n p ‖P.outerScale‖ ‖P.base‖ w := by
  classical
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let pred (z : ℂ) := ‖P.base‖^2*Erdos132.RingPhase.chordSq P.ratio z=w
  let u (v : rootsOfUnity n ℂ) := P.phase*rootValue v
  let v (j : Fin n) := phase n p j.val
  have one : Function.Injective u := fun x y eq => root_injective n (mul_left_cancel₀ P.phase_ne eq)
  have two : Function.Injective v := Erdos132.RegularRootParameters.direction_injective hn hp
  have equal := Erdos132.RingDirectionWeights.reindex u v one two cover pred
  have right : (univ : Finset (Fin n)).filter (fun k => pred (v k)) =
      univ.filter (fun k => sqChord n p ‖P.outerScale‖ ‖P.base‖ k.val=w) := by
    ext k
    simp only [mem_filter,mem_univ,true_and]
    change (‖P.base‖^2*Erdos132.RingPhase.chordSq P.ratio (phase n p k.val) = w) ↔ _
    rw [cross_formula]
  rw [right] at equal
  exact equal

theorem aligned_parameters (P : Model) (n : ℕ) [NeZero n] (aligned : P.phase^(2*n)=1) :
    ∃ p : ℕ, p ≤ 1 ∧ (Set.range (fun u : rootsOfUnity n ℂ => P.phase*rootValue u) =
      Set.range (fun j : Fin n => phase n p j.val)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have all : Set.range (rootValue (n := n)) = Erdos132.RegularRootParameters.powerRoots n :=
    (Erdos132.RegularRootParameters.root_value_range hn).trans (Erdos132.RegularRootParameters.range_direction_zero hn)
  have image : Set.range (fun u : rootsOfUnity n ℂ => P.phase*rootValue u) =
      (fun z : ℂ => P.phase*z) '' Erdos132.RegularRootParameters.powerRoots n := by
    rw [←all]
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨rootValue u,⟨u,rfl⟩,rfl⟩
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u,rfl⟩
  rcases Erdos132.RegularRootParameters.phase_cosets hn P.phase aligned with even|odd
  · exact ⟨0,by decide,image.trans even⟩
  · exact ⟨1,by decide,image.trans odd⟩

/-- One parity works simultaneously for every realized positive distance.
The formula contains only finite counts of explicitly indexed cosine tests. -/
theorem aligned_multiplicity (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (divides : m ∣ n) (aligned : P.phase^(2*n)=1) :
    ∃ p : ℕ, p ≤ 1 ∧ ∀ d : ℝ, 0 < d →
      pairMultiplicity (P.outer n∪P.inner m) d =
        (internalSectors n ‖P.outerScale‖ (d^2)*n + internalSectors m ‖P.base‖ (d^2)*m)/2+
        crossSectors n p ‖P.outerScale‖ ‖P.base‖ (d^2)*m := by
  obtain ⟨p,hp,cover⟩ := aligned_parameters P n aligned
  refine ⟨p,hp,?_⟩
  intro d hd
  rw [Erdos132.WeightedRingSpectrum.physical_multiplicity P n m divides hd,
    internal_reindex n,internal_reindex m,cross_reindex P n p hp (d^2) cover]

end Erdos132.IndexedRingWeights
#print axioms Erdos132.IndexedRingWeights.internal_reindex
#print axioms Erdos132.IndexedRingWeights.cross_reindex
#print axioms Erdos132.IndexedRingWeights.aligned_parameters
#print axioms Erdos132.IndexedRingWeights.aligned_multiplicity
