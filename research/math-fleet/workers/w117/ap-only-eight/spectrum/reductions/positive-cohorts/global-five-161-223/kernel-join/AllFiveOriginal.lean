import FiveModel21603
import FiveModel21604
import FiveModel21605
import FiveModel21606
import FiveModel21607
import FiveModel21608
import FiveModel21609
import FiveModel21610
import FiveModel21611
import FiveModel21612
import FiveModel21613
import FiveModel21614
import FiveModel21615
import FiveModel21616
import FiveModel21617
import FiveModel21619
import FiveModel21620
import FiveModel21621
import FiveModel21622

namespace W117Five161
open Green17Bridge

theorem globalFive (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (reds : ∀ i ∈ ([160,222,241,248,261] : List Nat), f i = true) : False := by
  apply fiveRed f hf _ reds
  change ∀ c ∈ [row21603, row21604, row21605, row21606, row21607, row21608, row21609, row21610, row21611, row21612, row21613, row21614, row21615, row21616, row21617, row21619, row21620, row21621, row21622], c.eval f = true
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
  refine prependProof f row21619 _ (model21619 f hf) ?_
  refine prependProof f row21620 _ (model21620 f hf) ?_
  refine prependProof f row21621 _ (model21621 f hf) ?_
  refine prependProof f row21622 _ (model21622 f hf) ?_
  simp

end W117Five161
