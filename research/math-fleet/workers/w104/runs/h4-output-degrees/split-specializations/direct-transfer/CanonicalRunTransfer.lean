import SixFromSlopes
import FleetResearch.W23.A401119.Subfield
import FleetResearch.W23.A401119.AbsoluteArtinSchreier

namespace MathFleet.W104.Mersenne
open MathFleet.W23.A401119 OMA.S_oeis_a401119 A401119.FoldedMersenne

private theorem folded_trace_eq {K : Type} [Field K] [CharP K 2] (u : K) (t : ℕ) :
    partialTrace u t = asTraceSum t u := by
  induction t with
  | zero => simp [partialTrace,asTraceSum]
  | succ t ih => rw [partialTrace,ih,asTraceSum_shift]

private theorem map_trace {K L : Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
    (f : K →+* L) (u : K) (t : ℕ) :
    partialTrace (f u) t = f (asTraceSum t u) := by
  rw [folded_trace_eq]
  simp only [asTraceSum,map_sum,map_pow]

/-- A collision of two nonzero half-field partial-trace slopes gives a lower
bound of six for the canonical full-field differential uniformity. -/
theorem canonical_six_of_collision {m : ℕ} (hm : m ≠ 0) (t : ℕ)
    (u v b : GaloisField 2 m) (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (eu : asTraceSum t u=b*u) (ev : asTraceSum t v=b*v) :
    6 ≤ diffUnif (m+m) (2^t-1) := by
  classical
  have hN : m+m≠0 := by omega
  obtain ⟨f⟩ := galoisField_subfield_embeds hm hN (dvd_add (dvd_refl m) (dvd_refl m))
  have lift (z : GaloisField 2 m) : ∃ x : GaloisField 2 (m+m), tag x = f z := by
    apply (galoisField_artinSchreier_iff hN (f z)).2
    apply asTraceSum_double_of_fixed
    let : Fintype (GaloisField 2 m) := Fintype.ofFinite _
    have hz : z^(2^m)=z := by
      rw [←GaloisField.card 2 m hm,Nat.card_eq_fintype_card,FiniteField.pow_card]
    rw [←map_pow,hz]
  have transfer (w : GaloisField 2 m) (ew : asTraceSum t w = b*w) :
      partialTrace (f w) t = f b*f w := by
    calc
      partialTrace (f w) t = f (asTraceSum t w) := map_trace f.toRingHom w t
      _ = f b * f w := by rw [ew,map_mul]
  obtain ⟨points,hi,hpoints⟩ := indexed_six_from_slopes t (f u) (f v) (f b)
    ((map_ne_zero f).mpr hu) ((map_ne_zero f).mpr hv)
    (fun e => hd (f.injective e)) (transfer u eu) (transfer v ev) (lift u) (lift v)
  have hsub : Set.range points ⊆ differenceFiber (2^t-1) 1 (f b) := by
    rintro _ ⟨i, rfl⟩
    exact hpoints i
  have hcard : 6 ≤ (differenceFiber (2^t-1) 1 (f b)).ncard := by
    simpa only [Set.ncard_range_of_injective hi, Nat.card_fin] using
      (Set.ncard_le_ncard hsub)
  exact hcard.trans (ncard_differenceFiber_le_diffUnif (m+m) (2^t-1)
    1 (f b) one_ne_zero)

#print axioms canonical_six_of_collision
end MathFleet.W104.Mersenne
