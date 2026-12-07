import FiveLabelPage00
import FiveLabelPage01
import FiveLabelPage02
import FiveLabelPage03
import FiveLabelPage04
import FiveLabelPage05
import FiveLabelPage06
import FiveLabelPage07
import FiveLabelPage08
import FiveLabelPage09
import FiveLabelPage10
import FiveLabelPage11
import FiveLabelPage12
import FiveLabelPage13
import FiveLabelPage14
import FiveLabelPage15
import FiveLabelPage16
import FiveLabelPage17
import FiveLabelPage18
import FiveLabelPage19
import FiveLabelPage20
import FiveLabelPage21
import FiveLabelPage22
import FiveLabelPage23
import FiveLabelPage24
import FiveLabelPage25
import FiveLabelPage26
import FiveLabelPage27
import FiveLabelPage28

namespace Erdos132.FiveLabelled
open Erdos132.FiveSixSeed (positiveKeys)
set_option maxRecDepth 65536
private theorem blocks : [block00,block01,block02,block03,block04,block05,block06,block07,block08,block09,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28].flatten = positiveKeys.toList := by decide +kernel

theorem covered (k) (hk : k∈positiveKeys.toList) : ∀ o∈orders, accepts (readWord k o)=true := by
  have good : positiveKeys.toList.all allOrders=true := by
    rw [←blocks]
    simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,accepted00,accepted01,accepted02,accepted03,accepted04,accepted05,accepted06,accepted07,accepted08,accepted09,accepted10,accepted11,accepted12,accepted13,accepted14,accepted15,accepted16,accepted17,accepted18,accepted19,accepted20,accepted21,accepted22,accepted23,accepted24,accepted25,accepted26,accepted27,accepted28,Bool.true_and]
  exact List.all_eq_true.mp (List.all_eq_true.mp good k hk)
end Erdos132.FiveLabelled
#print axioms Erdos132.FiveLabelled.covered
