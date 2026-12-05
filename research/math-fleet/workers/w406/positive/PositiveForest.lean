import MathFleet.W406.PositiveReflection

/-! Assembly rules for W114's postorder 47 subtree. W114 supplied the registered
certificate, Julian Ibarz's zero-three checker supplies the boundary predicate,
and TheBarLab supplied the ambient finite Erdős 1052 recurrence. -/
open Finset
namespace MathFleet.W406.PositiveForest
open MathFleet.W114

abbrev Fits (l : Nat) (s : PositiveNat.Child) : Prop :=
  Derives l s.1 s.2.1 s.2.2.1 s.2.2.2.toFinset

inductive Ready (l : Nat) : List PositiveNat.Child → Prop
  | nil : Ready l []
  | cons {s ss} : Fits l s → Ready l ss → Ready l (s :: ss)

theorem Ready.atMember {l : Nat} {cs : List PositiveNat.Child} (h : Ready l cs) :
    ∀ s ∈ cs, Fits l s := by
  induction h with
  | nil => simp
  | cons head _ tail =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | rest
    · exact head
    · exact tail _ rest

/-- Supply W114's positive row and its successors in their original order. -/
theorem step {l : Nat} (s : PositiveNat.Child) (p : PositiveNat.Prices)
    (cs : List PositiveNat.Child)
    (row : PositiveNative.pricedRow (l+1) s.1 s.2.1 s.2.2.1 s.2.2.2
      (ArchivedNat.Agreement.importPrices p) cs = true) (ready : Ready l cs) :
    Fits (l+1) s := by
  have ok := PositiveNative.checkedCanonical row
  apply PositiveReflection.derive (xs := s.2.2.2) (p := p) ok.1
  rw [ok.2]
  exact ready.atMember

theorem terminal {l b c D : Nat} {xs : List Nat} (hn : xs.Nodup)
    (row : PositiveNative.terminalRow (l+1) c D xs = true) : Fits (l+1) (b,c,D,xs) := by
  have h : 0 < l+1 ∧ 2 * (3^(c+1) * xs.prod) ≤ D := of_decide_eq_true row
  apply derive_terminal
  change 2 * (3^(c+1) * (∏ f ∈ xs.toFinset, f)) ≤ D
  have hp : (∏ f ∈ xs.toFinset, f) = xs.prod := by simp [List.prod_toFinset _ hn]
  rw [hp]
  exact h.2

end MathFleet.W406.PositiveForest
