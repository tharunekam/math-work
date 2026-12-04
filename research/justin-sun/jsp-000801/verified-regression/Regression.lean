module

public import RealBridge
public import Case24

@[expose] public section
namespace JSP801

/-- The conclusion is the literal negation of the pinned problem's second part. -/
example (xs : List ℕ) (d : ℕ) (hc : excludes xs (d+1) 1 = true)
    (hA : 1 ≤ (signedSet xs).card) (hgap : d < Nat.log 2 (signedSet xs).card) :
    ¬ (type_of% @Erdos963.erdos_963.parts.ii) :=
  refute_floor_signed xs d hc hA hgap

theorem arevalo24_signed_upper : Erdos963.f 48 ≤ 5 := by
  have H := f_le_of_check arevalo24 (signedSet arevalo24) 5 (fun _ hx ↦ mem_magnitudes hx) arevalo24_check
  have h : (signedSet arevalo24).card = 48 := by decide +kernel
  rwa [h] at H

#print axioms arevalo24_signed_upper
end JSP801
