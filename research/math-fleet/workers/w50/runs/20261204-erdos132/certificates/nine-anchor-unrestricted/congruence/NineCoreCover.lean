prelude
import Init.Data.List.Nat.Range
import Init.Data.Nat.Bitwise.Lemmas

namespace Erdos132.NineCoreCover

structure Link where
  orbit : Nat
  modelWord : Nat
  caseID : Nat
  palette : Nat
  coreWord : Nat
  siteBits : Nat
  colourBits : Nat

def edge (n word i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  (word >>> (3*(a*(2*n-a-1)/2+(b-a-1))))%8

def Link.site (c : Link) (i : Nat) : Nat := (c.siteBits >>> (4*i))%16
def Link.tag (c : Link) (i : Nat) : Nat := (c.colourBits >>> (3*i))%8

def Link.checked (c : Link) : Bool :=
  decide (0<c.palette ∧ c.palette≤7) &&
  ((List.range 13).all fun j => decide (c.site j<13) &&
    (List.range j).all fun i => decide (c.site i≠c.site j)) &&
  ((List.range c.palette).all fun j => decide (c.tag j<7) &&
    (List.range j).all fun i => decide (c.tag i≠c.tag j)) &&
  ((List.range 9).all fun j => (List.range j).all fun i =>
    decide (edge 9 c.coreWord i j<c.palette ∧
      edge 13 c.modelWord (c.site i) (c.site j)=c.tag (edge 9 c.coreWord i j)))

theorem site_data (c : Link) (h : c.checked=true) {j : Nat} (hj : j<13) :
    c.site j<13 ∧ ∀ i<j,c.site i≠c.site j := by
  have site := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
  obtain ⟨bound,others⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp site j (List.mem_range.mpr hj))
  exact ⟨of_decide_eq_true bound,fun i hi => of_decide_eq_true
    (List.all_eq_true.mp others i (List.mem_range.mpr hi))⟩

theorem tag_data (c : Link) (h : c.checked=true) {j : Nat} (hj : j<c.palette) :
    c.tag j<7 ∧ ∀ i<j,c.tag i≠c.tag j := by
  have tag := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  obtain ⟨bound,others⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp tag j (List.mem_range.mpr hj))
  exact ⟨of_decide_eq_true bound,fun i hi => of_decide_eq_true
    (List.all_eq_true.mp others i (List.mem_range.mpr hi))⟩

theorem restriction (c : Link) (h : c.checked=true) {i j : Nat} (ij : i<j) (bound : j<9) :
    edge 9 c.coreWord i j<c.palette ∧
      edge 13 c.modelWord (c.site i) (c.site j)=c.tag (edge 9 c.coreWord i j) :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 j (List.mem_range.mpr bound))
    i (List.mem_range.mpr ij))

end Erdos132.NineCoreCover
#print axioms Erdos132.NineCoreCover.site_data
#print axioms Erdos132.NineCoreCover.tag_data
#print axioms Erdos132.NineCoreCover.restriction
