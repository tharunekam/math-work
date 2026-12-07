import Five166Model21603
import Five166Model21604
import Five166Model21605
import Five166Model21606
import Five166Model21607
import Five166Model21608
import Five166Model21609
import Five166Model21610
import Five166Model21611
import Five166Model21612
import Five166Model21613
import Five166Model21614
import Five166Model21615
import Five166Model21616
import Five166Model21617
import Five166Model21618
import Five166Model21619
import Five166Model21620
import Five166Model21621
import Five166Model21622
import Five166Model21623
import Five166Model21624
import Five166Model21625
import Five166Model21626
import Five166Model21627
import Five166Model21628
import Five166Model21629
import Five166Model21630
import Five166Model21631

namespace W117Five166
open Green17Bridge

theorem globalFive (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (reds : ∀ i ∈ ([261,248,229,165,170] : List Nat), f i = true) : False := by
  apply fiveRed f hf _ reds
  change ∀ c ∈ [row21603, row21604, row21605, row21606, row21607, row21608, row21609, row21610, row21611, row21612, row21613, row21614, row21615, row21616, row21617, row21618, row21619, row21620, row21621, row21622, row21623, row21624, row21625, row21626, row21627, row21628, row21629, row21630, row21631], c.eval f = true
  refine prependProof f row21603 _ (model21603 f hf) ?_
  refine prependProof f row21604 _ (model21604 f hf) ?_
  refine prependProof f row21605 _ (model21605 f hf) ?_
  refine prependProof f row21606 _ (model21606 f hf) ?_
  refine prependProof f row21607 _ (model21607 f hf) ?_
  refine prependProof f row21608 _ (model21608 f hf) ?_
  refine prependProof f row21609 _ (model21609 f hf) ?_
  refine prependProof f row21610 _ (model21610 f hf) ?_
  refine prependProof f row21611 _ (model21611 f hf) ?_
  refine prependProof f row21612 _ (model21612 f hf) ?_
  refine prependProof f row21613 _ (model21613 f hf) ?_
  refine prependProof f row21614 _ (model21614 f hf) ?_
  refine prependProof f row21615 _ (model21615 f hf) ?_
  refine prependProof f row21616 _ (model21616 f hf) ?_
  refine prependProof f row21617 _ (model21617 f hf) ?_
  refine prependProof f row21618 _ (model21618 f hf) ?_
  refine prependProof f row21619 _ (model21619 f hf) ?_
  refine prependProof f row21620 _ (model21620 f hf) ?_
  refine prependProof f row21621 _ (model21621 f hf) ?_
  refine prependProof f row21622 _ (model21622 f hf) ?_
  refine prependProof f row21623 _ (model21623 f hf) ?_
  refine prependProof f row21624 _ (model21624 f hf) ?_
  refine prependProof f row21625 _ (model21625 f hf) ?_
  refine prependProof f row21626 _ (model21626 f hf) ?_
  refine prependProof f row21627 _ (model21627 f hf) ?_
  refine prependProof f row21628 _ (model21628 f hf) ?_
  refine prependProof f row21629 _ (model21629 f hf) ?_
  refine prependProof f row21630 _ (model21630 f hf) ?_
  refine prependProof f row21631 _ (model21631 f hf) ?_
  simp

end W117Five166
