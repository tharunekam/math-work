import Rule30Gap16Arrival

/-! Correspondence between normalized observer prefixes and simultaneous
western windows. An unreachable row width is also unreachable by any pair
of fixed physical observers at that displacement. -/

namespace W51.Gap16Packed.SpacetimeArrival

open W51.Gap16Packed.Spacetime W51.Gap16Packed.Arrival

/-- At age r, observer d reads the fixed column at physical position -d. -/
theorem physical_trace (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0))
    (update : ∀ t x, s (t+1) x=xor (s t (x-1)) (s t x || s t (x+1))) (d r : Nat) :
    trace d r=s (d+r) (-(d:Int)) := by
  have h := physical s start update (d+r) r
  simpa only [trace,show (r:Int)-((d+r:Nat):Int)=-(d:Int) by omega] using h

/-- A normalized common prefix can be observed whenever, and only whenever,
some simultaneous window agrees at the same displacement. -/
theorem observer_return (p r : Nat) :
    (∃ d, Prefix d (d+p) r) ↔ ∃ t, Window t (t+p) r := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨d+r,fun j hj => ?_⟩
    have later := farther h (r-j) j hj
    change (rows (d+(r-j)+j)).testBit j=(rows (d+p+(r-j)+j)).testBit j at later
    simpa only [show d+(r-j)+j=d+r by omega,show d+p+(r-j)+j=d+r+p by omega] using later
  · rintro ⟨t,h⟩
    refine ⟨t,fun j hj => ?_⟩
    exact low_bits_later rows rfl (fun _ => rfl) r t (t+p) j h j hj

/-- The first permanently escaping diagonal is the least age that no
separated pair of westward arrival observations can pass. -/
theorem observer_cutoff (p R U r : Nat) (positive : 0<p) (ok : verifies p R U=true) :
    (∃ d, Prefix d (d+p) r) ↔ r<R :=
  (observer_return p r).trans (exact_word_cutoff p R U positive ok rows rfl (fun _ => rfl) r)

#print axioms physical_trace
#print axioms observer_return
#print axioms observer_cutoff
end W51.Gap16Packed.SpacetimeArrival
