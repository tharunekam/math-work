module
prelude
public import GlobalParetoFrontier
public import FrontierNormalization

@[expose] public section
namespace Erdos41.TranslatedParetoPrice
open GlobalParetoFrontier SuffixPareto

def cost : List Nat → List Nat → Nat
  | w::weights,x::sites => w*x + cost weights sites
  | _,_ => 0

theorem monotone (weights sites bigger : List Nat) (h : Below sites bigger) :
    cost weights sites≤cost weights bigger := by
  induction weights generalizing sites bigger with
  | nil => exact Nat.le_refl _
  | cons w weights ih =>
    cases sites with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      cases bigger with
      | nil => exact False.elim h
      | cons y ys => exact Nat.add_le_add (Nat.mul_le_mul_left w h.1) (ih xs ys h.2)

/-- Every translate of any increasing block of B3 sites majorizes one
of the normalized Pareto faces, regardless of gaps elsewhere in the set. -/
theorem block {P : Nat → Prop} (B : PrefixTransplant.B3 P) (start : Nat)
    (s : List Nat) (inc : (0::s).Pairwise (· < ·)) (inside : ∀ x∈0::s,P (x+start))
    (faces : List (List Nat)) (closed : UnboundedSuffixCertificate.check s.length 0 [0] faces=true) :
    ∃ f∈faces,Below f s := by
  obtain ⟨after,up⟩ := List.pairwise_cons.mp inc
  refine UnboundedSuffixCertificate.covers (FrontierNormalization.pullback_add start B) s up ?_ 0 [0] ?_ ?_ ?_ faces closed
  · exact fun z hz => inside z (List.mem_cons_of_mem 0 hz)
  · intro z hz
    have eq : z=0 := by simpa using hz
    subst z
    exact inside 0 List.mem_cons_self
  · intro z hz
    have eq : z=0 := by simpa using hz
    omega
  · exact after

/-- An arbitrary nonnegative linear rank price can be minimized exactly
over the finite row list, and its lower bound holds inside every B3 row. -/
theorem weighted {P : Nat → Prop} (B : PrefixTransplant.B3 P) (start : Nat)
    (s : List Nat) (inc : (0::s).Pairwise (· < ·)) (inside : ∀ x∈0::s,P (x+start))
    (faces : List (List Nat)) (closed : UnboundedSuffixCertificate.check s.length 0 [0] faces=true)
    (weights : List Nat) (m : Nat) (low : ∀f∈faces,m≤cost weights f) : m≤cost weights s := by
  obtain ⟨f,hf,fs⟩ := block B start s inc inside faces closed
  exact Nat.le_trans (low f hf) (monotone weights f s fs)

end Erdos41.TranslatedParetoPrice
#print axioms Erdos41.TranslatedParetoPrice.block
#print axioms Erdos41.TranslatedParetoPrice.weighted
