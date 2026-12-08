import SevenNormalization
import PhysicalSixNormalization

namespace Erdos132.SevenNormalization

open Erdos132.DirectSixNormalization (Catalogue Page Normal input layout target permute_of_accepts)
open Erdos132.PackedSubword (Realizes restrict_realization)

theorem normal {s : Catalogue} {old : Nat} {pages : List Page}
    (okay : pages.all (fun p=>checked p s old)=true) (complete : layout 7 pages=true)
    (negative : ∀z<s.negativeCount,∀[NeZero (s.negativeShape z).k],
      ¬Realizes (s.negativeShape z).n (s.negativeShape z).k (s.negativeShape z).word) : Normal s 7 old := by
  intro raw under actual
  obtain ⟨r,ok⟩:=find_row okay complete under
  unfold valid at ok
  split at ok
  · obtain ⟨inside,embedding⟩:=Bool.and_eq_true_iff.mp ok
    have bounds:=of_decide_eq_true inside
    letI : NeZero (s.negativeShape (target r)).k:=⟨Nat.ne_of_gt bounds.2⟩
    exact False.elim (negative _ bounds.1 (restrict_realization embedding actual))
  · obtain ⟨inside,positive⟩:=Bool.and_eq_true_iff.mp ok
    exact ⟨_,of_decide_eq_true inside,permute_of_accepts positive⟩

end Erdos132.SevenNormalization
#print axioms Erdos132.SevenNormalization.normal
