import Init

/-! Finite numerical claims from an affine depth-two calculation.
The arithmetic-geometric hypotheses and the global height map are not asserted. -/
namespace JSP000550.AffineHilbert

def sums (prev : Nat) : List Nat → List Nat
  | [] => []
  | n::ns => let v := prev+n; v :: sums v ns

def twos (a b : Nat) : List Nat → List Nat
  | [] => []
  | n::ns => let v := a+n; v :: twos b v ns

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => f (iter f n x)

def hilbert (a b : Nat) :=
  iter (twos 0 0) b (iter (sums 0) a (1 :: List.replicate 36 0))
def loc := sums 0 (hilbert 2 5)
def glob := sums 0 (hilbert 4 2)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem weight36 :
    loc[36]? = some 1519012 ∧ glob[36]? = some 1517131 := by decide
theorem first_comparison :
    (List.zip (loc.take 36) (glob.take 36)).all (fun a => decide (a.1 ≤ a.2)) = true := by decide
theorem prior_terms :
    (hilbert 2 5).take 9 = [1,2,8,14,35,56,112,168,294] := by decide
theorem weight_eight_type_count :
    2 * 47 * 16^8 * (3*9*15*36*57*113*169) = 6407450246531178823680 := by decide
theorem unit_minor :
    (4*21 + 37*30 - 30*36) % 37 = 3 := by decide

#print axioms weight36
#print axioms first_comparison
#print axioms prior_terms
#print axioms weight_eight_type_count
#print axioms unit_minor
end JSP000550.AffineHilbert
