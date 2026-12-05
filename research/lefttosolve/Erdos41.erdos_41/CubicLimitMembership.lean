module
prelude
public import CubicLimitCounterexample

@[expose] public section
namespace Erdos41.CubicLimitMembership

/-- Finite approximation to membership in the set itself, using all possible
enumeration indices of a strictly increasing sequence of natural numbers. -/
def memberGuess (D h x : Nat) : Bool :=
  (List.range (x+1)).any fun i => decide (FrontierLimitPath.guess (fun t => D*t^3) 0 [] h i=x)

theorem stable (D : Nat) (f : Nat → Nat) (increasing : ∀i j,i<j → f i<f j)
    (approx : ∀i,∃H,∀h,H≤h → FrontierLimitPath.guess (fun t => D*t^3) 0 [] h i=f i) :
    ∀N,∃H,∀h,H≤h → ∀x,x≤N → (memberGuess D h x=true ↔ ∃i,f i=x) := by
  have lower (i : Nat) : i≤f i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have next := increasing i (i+1) (by omega); omega
  have uniform (n : Nat) : ∃H,∀h,H≤h → ∀i,i<n →
      FrontierLimitPath.guess (fun t => D*t^3) 0 [] h i=f i := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := approx n
      refine ⟨max a b,?_⟩
      intro h large i hi
      by_cases eq : i=n
      · exact eq ▸ hb h (Nat.le_trans (Nat.le_max_right _ _) large)
      · exact ha h (Nat.le_trans (Nat.le_max_left _ _) large) i (by omega)
  intro N
  obtain ⟨H,works⟩ := uniform (N+1)
  refine ⟨H,fun h large x hx => ?_⟩
  simp only [memberGuess,List.any_eq_true,decide_eq_true_eq,List.mem_range]
  constructor
  · rintro ⟨i,hi,eq⟩
    exact ⟨i,(works h large i (by omega)).symm.trans eq⟩
  · rintro ⟨i,eq⟩
    have hi := lower i
    exact ⟨i,by omega,(works h large i (by omega)).trans eq⟩

/-- Under bounded global finite minimax, the B₃ set can be chosen so that
the same total computable membership approximants eventually agree on every
finite interval simultaneously. -/
theorem cubic_witness
    (bounded : ∃D : Nat,∀n,FrontierMinimax.numerator (FrontierRationalMinimax.common n) n≤
      D*FrontierRationalMinimax.common n) :
    ∃(D : Nat) (f : Nat → Nat), (∀i j,i<j → f i<f j) ∧ (∀i,f i≤D*(i+1)^3) ∧
      PrefixTransplant.B3 (fun a => ∃i,f i=a) ∧
      ∀N,∃H,∀h,H≤h → ∀x,x≤N → (memberGuess D h x=true ↔ ∃i,f i=x) := by
  obtain ⟨D,f,inc,lim,valid,ap⟩ := CubicLimitCounterexample.bounded_minimax_iff.mp bounded
  exact ⟨D,f,inc,lim,valid,stable D f inc ap⟩

end Erdos41.CubicLimitMembership
#print axioms Erdos41.CubicLimitMembership.stable
#print axioms Erdos41.CubicLimitMembership.cubic_witness
