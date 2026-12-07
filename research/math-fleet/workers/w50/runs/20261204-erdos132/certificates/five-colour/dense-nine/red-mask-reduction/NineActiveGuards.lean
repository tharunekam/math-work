import NinePhysicalWeights
import NineMaskEncoding

namespace Erdos132.NineActiveGuards
open Erdos132.NineSpokeWeight Erdos132.RedMask Erdos132.NineMaskEncoding
open Erdos132.NinePhysicalTally Erdos132.NinePhysicalWeights

theorem high_mask (s : Selection) (word : Nat) (kind : s.kind=0) (arity : s.arity=7)
    (cutoff : s.cutoff=level s.weights (ordinary s.old))
    (h : MaskHeavy s.old (radialProfile 7 word) s.weights) :
    guard s (mask 7 word)=true := by
  simp only [guard,kind,arity,if_pos rfl,weight,cutoff,decide_eq_true_eq]
  exact h

theorem high_row (t : Trial) (word : Nat) (kind : t.kind=0) (arity : t.chart.frame.old+1=7)
    (cutoff : t.cutoff=level t.weights (ordinary t.old))
    (h : Heavy t.old (radialProfile 7 word) t.weights) :
    qualifies t word 0=true := by
  simp only [qualifies,kind,arity,if_pos rfl,cutoff,decide_eq_true_eq]
  exact h

theorem partner_mask (s : Selection) (word : Nat) (kind : s.kind=1) (arity : s.arity=7)
    (h : MaskPartner s.old s.first (radialProfile 7 word)) :
    guard s (mask 7 word)=true := by
  simp only [guard,kind,arity,if_neg (by decide : ¬1=0),if_pos rfl,weight,decide_eq_true_eq]
  exact h

theorem partner_row (t : Trial) (word hue : Nat) (kind : t.kind=1) (arity : t.chart.frame.old+1=7)
    (h : Passing t.old (radialProfile 7 word) t.first hue) :
    qualifies t word hue=true := by
  simp only [qualifies,kind,arity,if_neg (by decide : ¬1=0),if_pos rfl,decide_eq_true_eq]
  exact h

end Erdos132.NineActiveGuards
#print axioms Erdos132.NineActiveGuards.high_mask
#print axioms Erdos132.NineActiveGuards.high_row
#print axioms Erdos132.NineActiveGuards.partner_mask
#print axioms Erdos132.NineActiveGuards.partner_row
