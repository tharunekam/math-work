import AllOrderOriginalSupportIntervals
import AllOrderSignedPhysicalCandidates

namespace E138Regularity.Straightening
open Finset

/-- Every hypothetical signed word is tested against both zero extension
and the canonical output range of every modular operation. The bounds
need no compatibility assumption between two successive physical widths. -/
def normalizedLiftedValue : List (PositivePhysicalLevel × ℤ) → ℤ → ℤ → ℤ → Prop
  | [], x, low, high => low≤x ∧ x≤high
  | (A,n)::rest, x, low, high =>
      (0≤n ∧ n≤1) ∧ (0≤x ∧ x<A.width) ∧
      (0≤A.raw x-n*A.primeSize ∧ A.raw x-n*A.primeSize<A.primeSize) ∧
      normalizedLiftedValue rest (A.raw x-n*A.primeSize) low high

private theorem normalized_lift_mod {v n p : ℤ} (lower : 0≤v-n*p) (upper : v-n*p<p) :
    v%p=v-n*p := by
  calc
    _ = ((v-n*p)+n*p)%p := congrArg (fun t : ℤ => t%p) (by ring)
    _ = (v-n*p)%p := Int.add_mul_emod_self_right _ _ _
    _ = _ := Int.emod_eq_of_lt lower upper

theorem normalized_word_iff_honest (steps : List (PositivePhysicalLevel × ℤ)) (x low high : ℤ) :
    normalizedLiftedValue steps x low high ↔
      ActualPhysicalLiftPath (steps.map Prod.fst) x (steps.map Prod.snd) ∧
      PhysicalLevelsSupported (steps.map Prod.fst) x ∧
      low≤originalFinalValue (steps.map Prod.fst) x ∧ originalFinalValue (steps.map Prod.fst) x≤high := by
  induction steps generalizing x with
  | nil => simp [normalizedLiftedValue,ActualPhysicalLiftPath,PhysicalLevelsSupported,originalFinalValue]
  | cons step rest ih =>
    rcases step with ⟨A,n⟩
    simp only [List.map_cons,Prod.fst,Prod.snd,ActualPhysicalLiftPath,PhysicalLevelsSupported,
      originalFinalValue,normalizedLiftedValue]
    constructor
    · rintro ⟨digits,here,⟨lower,upper⟩,tail⟩
      have lift : A.cyclic x=A.raw x-n*A.primeSize := normalized_lift_mod lower upper
      rw [←lift] at tail
      obtain ⟨path,supp,lo,hi⟩ := (ih _).mp tail
      exact ⟨⟨⟨digits.1,digits.2,lift⟩,path⟩,⟨here,supp⟩,lo,hi⟩
    · rintro ⟨⟨⟨nl,nh,lift⟩,tail⟩,⟨here,supp⟩,lo,hi⟩
      refine ⟨⟨nl,nh⟩,here,?_,?_⟩
      · rw [←lift]
        exact ⟨Int.emod_nonneg _ A.modulus_pos.ne',Int.emod_lt_of_pos _ A.modulus_pos⟩
      · rw [←lift]
        exact (ih _).mpr ⟨tail,supp,lo,hi⟩

/-- The digit, the input window and the canonical output window are all
closed integer affine cuts on one terminal parameter. -/
def allNormalizedSignedCuts : List (PositivePhysicalLevel × ℤ) → OrdinarySignedLine → ℤ → ℤ → List SignedInheritedCut
  | [], l, low, high => [⟨l,low,high⟩]
  | (A,n)::rest, l, low, high =>
      ⟨⟨n,0⟩,0,1⟩::⟨l,0,A.width-1⟩::⟨throughPhysicalLevel A n l,0,A.primeSize-1⟩::
        allNormalizedSignedCuts rest (throughPhysicalLevel A n l) low high

theorem normalized_word_cut_identity (steps : List (PositivePhysicalLevel × ℤ)) (l : OrdinarySignedLine)
    (low high j : ℤ) : normalizedLiftedValue steps (l.atIndex j) low high ↔
      ∀ c∈allNormalizedSignedCuts steps l low high, c.lower≤c.line.atIndex j ∧ c.line.atIndex j≤c.upper := by
  induction steps generalizing l with
  | nil => simp [normalizedLiftedValue,allNormalizedSignedCuts]
  | cons step rest ih =>
    rcases step with ⟨A,n⟩
    change ((0≤n ∧ n≤1) ∧ (0≤l.atIndex j ∧ l.atIndex j<A.width) ∧
      (0≤A.raw (l.atIndex j)-n*A.primeSize ∧ A.raw (l.atIndex j)-n*A.primeSize<A.primeSize) ∧
      normalizedLiftedValue rest (A.raw (l.atIndex j)-n*A.primeSize) low high) ↔ _
    rw [←through_level_original_line A n l j,ih]
    simp only [allNormalizedSignedCuts,List.forall_mem_cons]
    have constant : (⟨n,0⟩ : OrdinarySignedLine).atIndex j=n := by simp [OrdinarySignedLine.atIndex]
    rw [constant]
    omega

theorem normalized_signed_word_interval (W : ℕ) (steps : List (PositivePhysicalLevel × ℤ))
    (l : OrdinarySignedLine) (low high : ℤ) :
    let S := (range W).filter (fun j => normalizedLiftedValue steps (l.atIndex (j:ℤ)) low high)
    S=∅ ∨ ∃ u v : ℕ, u≤v ∧ v<W ∧ S=Icc u v := by
  classical
  intro S
  let cuts := allNormalizedSignedCuts steps l low high
  let atCut (i : Fin cuts.length) := cuts.get i
  let T := (range W).filter (fun j : ℕ => ∀ i : Fin cuts.length,
    (atCut i).lower≤(atCut i).line.origin+(j:ℤ)*(atCut i).line.stride ∧
    (atCut i).line.origin+(j:ℤ)*(atCut i).line.stride≤(atCut i).upper)
  have same : S=T := by
    ext j
    simp only [S,T,mem_filter]
    apply and_congr_right
    intro _
    rw [normalized_word_cut_identity]
    constructor
    · intro h i
      exact h (atCut i) (List.get_mem _ _)
    · intro h c present
      obtain ⟨i,eq⟩ := List.mem_iff_get.mp present
      exact eq ▸ h i
  rw [same]
  exact simultaneous_integer_affine_clips W (fun i : Fin cuts.length => (atCut i).line.origin)
    (fun i => (atCut i).line.stride) (fun i => (atCut i).lower) (fun i => (atCut i).upper)

end E138Regularity.Straightening
