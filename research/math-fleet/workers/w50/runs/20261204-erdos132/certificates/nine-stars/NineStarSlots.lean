import NineStarThreshold

namespace Erdos132.NineStarSlots
open Erdos132.NineStarBudget (Test)

def slot (i j : Nat) : Nat := i*(25-i)/2+(j-i-1)

def internal : List Nat :=
  (List.range 9).flatMap fun i => ((List.range 9).filter fun j => decide (i<j)).map (slot i)

def spokes (newSite : Nat) : List Nat := (List.range 9).map fun i => slot i (9+newSite)

def exterior : List Nat :=
  (List.range 4).flatMap fun i => ((List.range 4).filter fun j => decide (i<j)).map
    (fun j => slot (9+i) (9+j))

set_option maxRecDepth 20000

theorem partition :
    (internal++spokes 0++spokes 1++spokes 2++spokes 3++exterior).Perm (List.range 78) := by
  decide +kernel

theorem no_more_star_edges (p : Nat → Bool) :
    internal.countP p + (spokes 0).countP p + (spokes 1).countP p +
      (spokes 2).countP p + (spokes 3).countP p ≤ (List.range 78).countP p := by
  have h := partition.countP_eq p
  simp only [List.countP_append] at h
  omega

/-- The code for a distance is an arbitrary predicate on the 78 physical
unordered edge slots. The four sites are enumerated by increasing local
candidate index; their arrangement on slots 9 through 12 is arbitrary. -/
theorem fits_if_realized {r : Test} {i j k l : Nat}
    (p : Nat → Nat → Bool) (cap : Nat → Nat)
    (total : ∀ q, (List.range 78).countP (p q) ≤ cap q)
    (room : ∀ q, cap q - internal.countP (p q) ≤ r.room.getD q 0)
    (h₀ : ∀ q, r.star i q=(spokes 0).countP (p q))
    (h₁ : ∀ q, r.star j q=(spokes 1).countP (p q))
    (h₂ : ∀ q, r.star k q=(spokes 2).countP (p q))
    (h₃ : ∀ q, r.star l q=(spokes 3).countP (p q)) :
    ∀ q, r.star i q+r.star j q+r.star k q+r.star l q ≤ r.room.getD q 0 := by
  intro q
  rw [h₀,h₁,h₂,h₃]
  have count := no_more_star_edges (p q)
  have max := total q
  have left := room q
  omega

theorem excludes_realized_rows {r : Test} (valid : r.checked=true)
    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (outside : l<r.profiles.length)
    (p : Nat → Nat → Bool) (cap : Nat → Nat)
    (total : ∀ q, (List.range 78).countP (p q) ≤ cap q)
    (room : ∀ q, cap q - internal.countP (p q) ≤ r.room.getD q 0)
    (h₀ : ∀ q, r.star i q=(spokes 0).countP (p q))
    (h₁ : ∀ q, r.star j q=(spokes 1).countP (p q))
    (h₂ : ∀ q, r.star k q=(spokes 2).countP (p q))
    (h₃ : ∀ q, r.star l q=(spokes 3).countP (p q)) : False :=
  r.excludes valid ij jk kl outside (fits_if_realized p cap total room h₀ h₁ h₂ h₃)

theorem excludes_threshold_rows {r : Test} {threshold : Nat} (valid : r.thresholdOK threshold=true)
    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (outside : l<r.profiles.length)
    (p : Nat → Nat → Bool) (cap : Nat → Nat)
    (total : ∀ q, (List.range 78).countP (p q) ≤ cap q)
    (room : ∀ q, cap q - internal.countP (p q) ≤ r.room.getD q 0)
    (h₀ : ∀ q, r.star i q=(spokes 0).countP (p q))
    (h₁ : ∀ q, r.star j q=(spokes 1).countP (p q))
    (h₂ : ∀ q, r.star k q=(spokes 2).countP (p q))
    (h₃ : ∀ q, r.star l q=(spokes 3).countP (p q)) : False :=
  r.threshold_excludes valid ij jk kl outside (fits_if_realized p cap total room h₀ h₁ h₂ h₃)

/-- The nonnegative certificate encoding includes the base frequency in every
candidate count and multiplies the actual spoke count by four. -/
theorem encoded_threshold_rows {r : Test} {h : Nat} (valid : r.thresholdOK h=true)
    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (outside : l<r.profiles.length)
    (p : Nat → Nat → Bool) (cap : Nat → Nat)
    (total : ∀ q, (List.range 78).countP (p q) ≤ cap q)
    (room : ∀ q, 4*cap q ≤ r.room.getD q 0)
    (h₀ : ∀ q, r.star i q=internal.countP (p q)+4*(spokes 0).countP (p q))
    (h₁ : ∀ q, r.star j q=internal.countP (p q)+4*(spokes 1).countP (p q))
    (h₂ : ∀ q, r.star k q=internal.countP (p q)+4*(spokes 2).countP (p q))
    (h₃ : ∀ q, r.star l q=internal.countP (p q)+4*(spokes 3).countP (p q)) : False := by
  apply r.threshold_excludes valid ij jk kl outside
  intro q
  rw [h₀,h₁,h₂,h₃]
  have count := no_more_star_edges (p q)
  have max := total q
  have bound := room q
  omega

end Erdos132.NineStarSlots
#print axioms Erdos132.NineStarSlots.partition
#print axioms Erdos132.NineStarSlots.no_more_star_edges
#print axioms Erdos132.NineStarSlots.excludes_realized_rows

#print axioms Erdos132.NineStarSlots.excludes_threshold_rows

#print axioms Erdos132.NineStarSlots.encoded_threshold_rows
