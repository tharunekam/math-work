# Inclusion-maximal canonical cubic witnesses

If a nondecreasing deadline admits any infinite B₃ sequence, the empty-rooted path obtained by taking the least viable child has an inclusion-maximal range. For an omitted integer x, take the least index i with x below the ith path value. Every preceding point is smaller than x. If adjoining x preserved B₃, the original infinite tail starting at position i would remain legal after x. Every original point would move one position to the right, where the nondecreasing deadline is at least its former deadline. The child's viability would contradict minimality of the ith choice.

Integer translation preserves all finite cubic bounds, so at the empty root the least viable first value is zero. Failure of B₃ on adjoining x has a finite witness. The equal triple sums responsible involve at most six entries. Keeping just the old entries and one chosen seed gives a finite subrow where the three exact bit tests recover an equation of one of the following forms.

- x+a+b=c+d+e
- 2x+a=c+d+e
- 3x=c+d+e

All displayed old entries can be required to differ from x. Conversely each such equation with old entries different from x certifies that x is missing from any B₃ set. For the maximal cubic range this gives an exact characterization of its complement from at most five positive membership facts. The same range has the previously established computably bounded membership approximation.

FrontierPositiveObstructions.bounded_iff proves both directions of the equivalence between bounded finite minimax and existence of the normalized, positively certified cubic witness. FrontierObservation supplies the executable three-way decision on a finite list of observed members. Every conclusive decision holds in the entire ambient B₃ set. For a maximal set, every nested positive enumeration eventually yields conclusive decisions simultaneously on each finite interval, with no assumption on the arrival order of its elements.

The complete local kernel receipts for FrontierMaximalPath, FrontierSaturatedWitness, FrontierPositiveObstructions and FrontierObservation are in maximal-cubic-positive-observations-kernel.json. The results use only the standard Lean axioms. They characterize hypothetical bounded cubic minimax and the associated canonical counterexamples.
