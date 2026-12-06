# Diagonal selection for singular free sets

The core Lean proofs construct the rowwise injections in Hajnal's singular-cardinal argument. Each vertex has a countable enumeration of outgoing edges. Earlier rows are split into disjoint columns. Each outgoing edge can hit only one of those columns, so the labels of all its targets have one strict bound. Inside the current row a full monochromatic subrow is split again. One common column above all row cutoffs keeps a full copy of each row and avoids every backward edge. Within-row freedom and absence of forward edges are explicit hypotheses.

Native Lean 4.33.1 accepted the three bounded-hit declarations and both recursive selection declarations. The cardinal arithmetic that supplies the row-splitting and bounding hypotheses has separate source and is awaiting its Mathlib build. The existence of suitable rows for a general singular cardinal remains an additional step.

András Hajnal, *Proof of a conjecture of B. Ruziewicz*, Fundamenta Mathematicae 50 (1961), 123–128. [Original paper](https://doi.org/10.4064/fm-50-2-123-128). [Exposition of the singular case in Theorem 9.3](https://www.math.cmu.edu/~rami/MOAB1.pdf#page=772).
