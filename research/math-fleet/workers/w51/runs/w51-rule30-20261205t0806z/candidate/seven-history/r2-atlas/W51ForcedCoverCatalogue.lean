import W51ForcedCoverage
import W51ForcedCoverGroup00
import W51ForcedCoverGroup01
import W51ForcedCoverGroup02
import W51ForcedCoverGroup03
import W51ForcedCoverGroup04
import W51ForcedCoverGroup05
import W51ForcedCoverGroup06
import W51ForcedCoverGroup07
import W51ForcedCoverGroup08
import W51ForcedCoverGroup09
import W51ForcedCoverGroup10
import W51ForcedCoverGroup11
import W51ForcedCoverGroup12
import W51ForcedCoverGroup13
import W51ForcedCoverGroup14
import W51ForcedCoverGroup15

/-! Hee-San's R2.H2 restricted to p≤32 and western support below 12.
The ground certificate covers all 4096 words, every starting age
0 through 31, and every stride 2 through 32. -/
namespace W51.ForcedCoverCatalogue

theorem all_seeds : ∀ i : Fin 4096, W51.ForcedCover.accepts i.val 450=true := by
  have full : W51.ForcedCoverRange.Window 0 4096 :=
    (W51.ForcedCoverRange.append 0 2048 2048
      (W51.ForcedCoverRange.append 0 1024 1024
      (W51.ForcedCoverRange.append 0 512 512
      (W51.ForcedCoverRange.append 0 256 256
      W51.ForcedCoverGroup00.covered
      W51.ForcedCoverGroup01.covered)
      (W51.ForcedCoverRange.append 512 256 256
      W51.ForcedCoverGroup02.covered
      W51.ForcedCoverGroup03.covered))
      (W51.ForcedCoverRange.append 1024 512 512
      (W51.ForcedCoverRange.append 1024 256 256
      W51.ForcedCoverGroup04.covered
      W51.ForcedCoverGroup05.covered)
      (W51.ForcedCoverRange.append 1536 256 256
      W51.ForcedCoverGroup06.covered
      W51.ForcedCoverGroup07.covered)))
      (W51.ForcedCoverRange.append 2048 1024 1024
      (W51.ForcedCoverRange.append 2048 512 512
      (W51.ForcedCoverRange.append 2048 256 256
      W51.ForcedCoverGroup08.covered
      W51.ForcedCoverGroup09.covered)
      (W51.ForcedCoverRange.append 2560 256 256
      W51.ForcedCoverGroup10.covered
      W51.ForcedCoverGroup11.covered))
      (W51.ForcedCoverRange.append 3072 512 512
      (W51.ForcedCoverRange.append 3072 256 256
      W51.ForcedCoverGroup12.covered
      W51.ForcedCoverGroup13.covered)
      (W51.ForcedCoverRange.append 3584 256 256
      W51.ForcedCoverGroup14.covered
      W51.ForcedCoverGroup15.covered))))
  intro i
  simpa only [Nat.zero_add] using full i

theorem canonical (w : Nat → Bool) (X : Nat → Nat → Bool) (p : Nat)
    (positive : 0<p) (maxPeriod : p≤32) (period : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true)
    (isolated : ∀ t, w t=true → w (t+1)=false) (finite : ∀ j, 12≤j → X 0 j=false)
    (boundary : ∀ t, X (t+1) 0=xor (X t 1) (X t 0 || w t))
    (interior : ∀ t j, X (t+1) (j+1)=xor (X t (j+2)) (X t (j+1) || X t j)) :
    ∃ t, t<450 ∧ w t=true ∧ X t 0=w (t+1) :=
  W51.ForcedCoverage.bounded_canonical all_seeds w X p positive maxPeriod period black
    isolated finite boundary interior

#print axioms all_seeds
#print axioms canonical
end W51.ForcedCoverCatalogue
