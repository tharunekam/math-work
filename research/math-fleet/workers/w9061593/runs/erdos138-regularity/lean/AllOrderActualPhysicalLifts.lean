import NestedSignedIntegerClips

namespace E138Regularity.Straightening

/-- One earlier physical layer after selecting its original frozen vertex.
The common-step drift bound applies to its entire inherited support. -/
structure PositivePhysicalLevel where
  primeSize : ℤ
  translation : ℤ
  stride : ℤ
  width : ℤ
  modulus_pos : 0<primeSize
  translation_range : 0≤translation ∧ translation<primeSize
  stride_nonnegative : 0≤stride
  drift : stride*width≤primeSize

def PositivePhysicalLevel.raw (A : PositivePhysicalLevel) (x : ℤ) : ℤ := A.translation+A.stride*x
def PositivePhysicalLevel.cyclic (A : PositivePhysicalLevel) (x : ℤ) : ℤ := A.raw x%A.primeSize

def PhysicalLevelsSupported : List PositivePhysicalLevel → ℤ → Prop
  | [], _ => True
  | A::rest, x => (0≤x ∧ x<A.width) ∧ PhysicalLevelsSupported rest (A.cyclic x)

/-- Integer lift numbers are kept as a list. Each actual positive parent
permits only zero or one, independently of the number of earlier primes. -/
def ActualPhysicalLiftPath : List PositivePhysicalLevel → ℤ → List ℤ → Prop
  | [], _, ns => ns=[]
  | _::_, _, [] => False
  | A::rest, x, n::ns =>
      (0≤n ∧ n≤1 ∧ A.cyclic x=A.raw x-n*A.primeSize) ∧ ActualPhysicalLiftPath rest (A.cyclic x) ns

theorem unique_actual_lifts_all_orders (levels : List PositivePhysicalLevel) (x : ℤ)
    (supported : PhysicalLevelsSupported levels x) : ∃! ns, ActualPhysicalLiftPath levels x ns := by
  induction levels generalizing x with
  | nil => exact ⟨[],rfl,fun _ h => h⟩
  | cons A rest ih =>
    obtain ⟨here,later⟩ := supported
    obtain ⟨n,hn,uniqueN⟩ := unique_positive_parent_lift A.modulus_pos A.translation_range
      A.stride_nonnegative here A.drift
    obtain ⟨ns,hs,uniqueS⟩ := ih (A.cyclic x) later
    refine ⟨n::ns,⟨hn,hs⟩,?_⟩
    intro other h
    cases other with
    | nil => exact False.elim h
    | cons m ms =>
      obtain ⟨first,tail⟩ := h
      rw [uniqueN m first,uniqueS ms tail]

theorem actual_physical_lift_digits {levels : List PositivePhysicalLevel} {x : ℤ} {ns : List ℤ}
    (valid : ActualPhysicalLiftPath levels x ns) :
    ns.length=levels.length ∧ ∀ n∈ns, n=0 ∨ n=1 := by
  induction levels generalizing x ns with
  | nil =>
    have empty : ns=[] := valid
    rw [empty]
    simp
  | cons A rest ih =>
    cases ns with
    | nil => exact False.elim valid
    | cons m ms =>
      obtain ⟨⟨lower,upper,_⟩,tail⟩ := valid
      obtain ⟨len,digits⟩ := ih tail
      refine ⟨by simp [len],?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl|other
      · omega
      · exact digits n other

structure OrdinarySignedLine where
  origin : ℤ
  stride : ℤ

def OrdinarySignedLine.atIndex (l : OrdinarySignedLine) (j : ℤ) : ℤ := l.origin+j*l.stride

def throughPhysicalLevel (A : PositivePhysicalLevel) (n : ℤ) (l : OrdinarySignedLine) : OrdinarySignedLine :=
  ⟨A.translation+A.stride*l.origin-n*A.primeSize,A.stride*l.stride⟩

theorem through_level_original_line (A : PositivePhysicalLevel) (n : ℤ) (l : OrdinarySignedLine) (j : ℤ) :
    (throughPhysicalLevel A n l).atIndex j=A.raw (l.atIndex j)-n*A.primeSize := by
  unfold throughPhysicalLevel OrdinarySignedLine.atIndex PositivePhysicalLevel.raw
  ring

/-- On a fixed sequence of actual lifts every intermediate and final
coordinate is an integer affine function of the same original signed
parameter. This applies in particular to all higher-order k≥8 branches
once their positive-density analytic charts have been supplied. -/
def finalPhysicalLine : List (PositivePhysicalLevel × ℤ) → OrdinarySignedLine → OrdinarySignedLine
  | [], l => l
  | (A,n)::rest, l => finalPhysicalLine rest (throughPhysicalLevel A n l)

def finalLiftedValue : List (PositivePhysicalLevel × ℤ) → ℤ → ℤ
  | [], x => x
  | (A,n)::rest, x => finalLiftedValue rest (A.raw x-n*A.primeSize)

theorem all_order_signed_line (levels : List (PositivePhysicalLevel × ℤ)) (l : OrdinarySignedLine) (j : ℤ) :
    (finalPhysicalLine levels l).atIndex j=finalLiftedValue levels (l.atIndex j) := by
  induction levels generalizing l with
  | nil => rfl
  | cons level rest ih =>
    rcases level with ⟨A,n⟩
    change (finalPhysicalLine rest (throughPhysicalLevel A n l)).atIndex j=
      finalLiftedValue rest (A.raw (l.atIndex j)-n*A.primeSize)
    rw [ih,through_level_original_line]

theorem signed_candidates_all_orders {B W : ℕ} (depth : ℕ) (terminal : 3*B≤6*W+6) :
    (3*B)*2^depth≤6*(W+1)*2^depth :=
  Nat.mul_le_mul_right _ (by omega)

end E138Regularity.Straightening
