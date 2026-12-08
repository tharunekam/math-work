import SixPinPairCensus
import PhysicalWordRestriction

namespace Erdos132.SixPinPairCensus
open Erdos132.PackedSubword (Realizes rejects_larger)
open Erdos132.SixPinClique (colors)

theorem Census.accepts_physical {c : Census} (valid : c.valid=true)
    (bad : ∀g∈c.groups,∀z∈g.bans,∀ [NeZero z.k],¬Realizes z.n z.k z.word)
    {a b h : Nat} (ha : a∈c.bank.stars) (hb : b∈c.bank.stars) (lt : a<b) (small : h<5)
    (eligible : Erdos132.SixPinPairCensus.eligible c.bank a b h=true)
    (actual : Realizes 8 5 (superword c.bank a b h)) : h∈colors c.bank a b := by
  rcases Census.alternatives valid ha hb lt small eligible with yes|blocked
  · exact yes
  · obtain ⟨g,hg,z,hz,_,_,hue,proof⟩:=blocked
    obtain ⟨width,embedding⟩:=Bool.and_eq_true_iff.mp proof
    letI : NeZero z.k:=⟨Nat.ne_of_gt (of_decide_eq_true width)⟩
    rw [hue] at embedding
    exact False.elim ((rejects_larger embedding (bad g hg z hz)) actual)

end Erdos132.SixPinPairCensus
#print axioms Erdos132.SixPinPairCensus.Census.accepts_physical
