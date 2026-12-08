import AllOrderActualPhysicalLifts

namespace E138Regularity.Straightening
open Finset Classical

def originalFinalValue : List PositivePhysicalLevel → ℤ → ℤ
  | [], x => x
  | A::rest, x => originalFinalValue rest (A.cyclic x)

def supportedLiftedValue : List (PositivePhysicalLevel × ℤ) → ℤ → ℤ → ℤ → Prop
  | [], x, low, high => low≤x ∧ x≤high
  | (A,n)::rest, x, low, high => (0≤x ∧ x<A.width) ∧
      supportedLiftedValue rest (A.raw x-n*A.primeSize) low high

/-- Substituting the actual unique lift at each earlier window preserves
every zero-extension test and the final ordinary support exactly. -/
theorem supported_actual_path_iff {levels : List PositivePhysicalLevel} {ns : List ℤ} {x : ℤ}
    (valid : ActualPhysicalLiftPath levels x ns) (low high : ℤ) :
    supportedLiftedValue (levels.zip ns) x low high ↔
      PhysicalLevelsSupported levels x ∧ low≤originalFinalValue levels x ∧ originalFinalValue levels x≤high := by
  induction levels generalizing ns x with
  | nil =>
    have empty : ns=[] := valid
    subst ns
    simp [supportedLiftedValue,PhysicalLevelsSupported,originalFinalValue]
  | cons A rest ih =>
    cases ns with
    | nil => exact False.elim valid
    | cons n ns =>
      obtain ⟨⟨_,_,lift⟩,later⟩ := valid
      change (0≤x ∧ x<A.width) ∧ supportedLiftedValue (rest.zip ns) (A.raw x-n*A.primeSize) low high ↔
        ((0≤x ∧ x<A.width) ∧ PhysicalLevelsSupported rest (A.cyclic x)) ∧
          low≤originalFinalValue rest (A.cyclic x) ∧ originalFinalValue rest (A.cyclic x)≤high
      rw [←lift,ih later]
      exact and_assoc.symm

structure SignedInheritedCut where
  line : OrdinarySignedLine
  lower : ℤ
  upper : ℤ

def allSignedInheritedCuts : List (PositivePhysicalLevel × ℤ) → OrdinarySignedLine → ℤ → ℤ → List SignedInheritedCut
  | [], l, low, high => [⟨l,low,high⟩]
  | (A,n)::rest, l, low, high => ⟨l,0,A.width-1⟩::allSignedInheritedCuts rest (throughPhysicalLevel A n l) low high

theorem signed_path_cut_identity (steps : List (PositivePhysicalLevel × ℤ)) (l : OrdinarySignedLine) (low high j : ℤ) :
    supportedLiftedValue steps (l.atIndex j) low high ↔
      ∀ c∈allSignedInheritedCuts steps l low high, c.lower≤c.line.atIndex j ∧ c.line.atIndex j≤c.upper := by
  induction steps generalizing l with
  | nil => simp [supportedLiftedValue,allSignedInheritedCuts]
  | cons step rest ih =>
    rcases step with ⟨A,n⟩
    change ((0≤l.atIndex j ∧ l.atIndex j<A.width) ∧
      supportedLiftedValue rest (A.raw (l.atIndex j)-n*A.primeSize) low high) ↔ _
    rw [←through_level_original_line A n l j,ih]
    simp only [allSignedInheritedCuts,List.forall_mem_cons]
    exact and_congr_left (fun _ => and_congr_right (fun _ => by omega))

/-- Any number of actual modular ancestors leaves at most one ordinary
parameter interval on a fixed signed branch. In particular the number
of active sites or the number of preceding prime levels does not multiply
the number of contiguous components of that one branch. -/
theorem signed_support_interval_all_orders (W : ℕ) (steps : List (PositivePhysicalLevel × ℤ))
    (l : OrdinarySignedLine) (low high : ℤ) :
    let S := (range W).filter (fun j => supportedLiftedValue steps (l.atIndex (j:ℤ)) low high)
    S=∅ ∨ ∃ u v : ℕ, u≤v ∧ v<W ∧ S=Icc u v := by
  classical
  intro S
  let cuts := allSignedInheritedCuts steps l low high
  let atCut (i : Fin cuts.length) := cuts.get i
  let T := (range W).filter (fun j : ℕ => ∀ i : Fin cuts.length,
    (atCut i).lower≤(atCut i).line.origin+(j:ℤ)*(atCut i).line.stride ∧
    (atCut i).line.origin+(j:ℤ)*(atCut i).line.stride≤(atCut i).upper)
  have same : S=T := by
    ext j
    simp only [S,T,mem_filter]
    apply and_congr_right
    intro _
    rw [signed_path_cut_identity]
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
