import TenSparseCubicBank
import TenSparseAttachmentCore
import ReflectedBankSoundness
import FiveColourEmbedding

namespace Erdos132.TenSparseObstructions
open Erdos132.PatternRestriction (Realizable)
open Erdos132.FiveColourEmbedding (hue excludes)

theorem physically_excluded {r : Row} (ok : attached r = true) :
    ¬ Realizable (hue (n:=10) (k:=5) r.large) := by
  obtain ⟨inside,edges⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,hs,matches⟩ := List.any_eq_true.mp inside
  have same : s.word = r.small := by simpa only [beq_iff_eq] using matches
  apply excludes edges
  rw [← same]
  exact Erdos132.ReflectedBank.no_realization (by decide) signed hs

end Erdos132.TenSparseObstructions
#print axioms Erdos132.TenSparseObstructions.physically_excluded
