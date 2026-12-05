import Rule30Gap16ArrivalAnchors06

/-! Sharp *temporal* onset of both returns, distinct from the normalized
arrival onset. At tick 117,323 both candidate returns already disagree at
coordinate 87,865. -/

namespace W51.Gap16Packed.SharpTime

open W51.Gap16Packed.Spacetime W51.Gap16Packed.Arrival
open W51.Gap16Packed.Chain W51.Gap16Packed.ArrivalCertificate

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem phase16 : differs 87867 16 87865 (ticks cap 827 row116496)=true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem phase32 : differs 87867 32 87865 (ticks cap 827 row116496)=true := by decide +kernel

private theorem before (p : Nat)
    (bad : differs 87867 p 87865 (packed 87867 117323)=true) :
    (rows 117323).testBit 87865 ≠ (rows (117323+p)).testBit 87865 := by
  have impossible := difference 29458 p 87867 87865 (by decide) bad
  change (rows (29458+87865)).testBit 87865 ≠ (rows (29458+p+87865)).testBit 87865 at impossible
  simpa only [show 29458+p+87865=117323+p by omega] using impossible

private theorem threshold (r p : Nat) (bound : 87865≤r)
    (initial : Window 117324 (117324+p) r)
    (bad : (rows 117323).testBit 87865 ≠ (rows (117323+p)).testBit 87865) (t : Nat) :
    Window t (t+p) r ↔ 117324≤t := by
  constructor
  · intro same
    apply Classical.byContradiction
    intro early
    have later := low_bits_later rows rfl (fun _ => rfl) r t (t+p) (117323-t) same 87865 bound
    rw [show t+(117323-t)=117323 by omega,show t+p+(117323-t)=117323+p by omega] at later
    exact bad later
  · intro late
    have later := low_bits_later rows rfl (fun _ => rfl) r 117324 (117324+p) (t-117324) initial
    simpa only [Window,show 117324+(t-117324)=t by omega,show 117324+p+(t-117324)=t+p by omega] using later

/-- Exactly the same first tick begins the eventual sixteen-step cycle of
the lower 87,867 bits and the thirty-two-step cycle of all 87,868 bits. -/
theorem exact_time (t : Nat) :
    (Window t (t+16) 87866 ↔ 117324≤t) ∧ (Window t (t+32) 87867 ↔ 117324≤t) := by
  have row := advanceFrom 116496 827 row116496 at116496
  have bad16 := before 16 (transport (differs 87867 16 87865) 117323 _ row phase16)
  have bad32 := before 32 (transport (differs 87867 32 87865) 117323 _ row phase32)
  have faithful := agrees_with_rows 87867 rows rfl (fun _ => rfl)
  obtain ⟨low,rep,_⟩ := windows 16 87867 117324 sixteen
  constructor
  · apply threshold 87866 16 (by decide) _ bad16
    intro j hj
    exact (faithful _ j (by omega)).symm.trans ((low j (by omega)).trans (faithful _ j (by omega)))
  · apply threshold 87867 32 (by decide) _ bad32
    intro j hj
    exact (faithful _ j hj).symm.trans ((rep j hj).trans (faithful _ j hj))

#print axioms exact_time
end W51.Gap16Packed.SharpTime
