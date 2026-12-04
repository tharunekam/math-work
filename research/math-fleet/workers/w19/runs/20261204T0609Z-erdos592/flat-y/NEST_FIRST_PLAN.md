# First-host finite certificate: construction and verification boundary

Let the three independently sized pairs be AB, AC, BC. Each pair with
parameter n has n+1 first-owner gaps X and n second-owner gaps Y. Assume
all prescribed gaps lie in [1,K]. The proposed theorem needs only

    X_AB[0] = max(X_AC).

There is no equality assumption on lengths, second profiles, or their
alphabets beyond the common bound. It specializes to the usual S(0)
construction when the profiles agree and their first gap is maximal.

## The common event word

Let p=n_AB, q=n_AC, r=n_BC. The initial A event is marked in AB and AC.
Play r BC-only B,C rounds. The next three events are BC-only B, shared
C (last BC-right, first AC-right), and shared B (last BC-left, first
AB-right). Play q AC-only A,C rounds and one shared A (last AC-left,
second AB-left). Both C-incident clocks are now terminal. Finish with p
AB-only B,A rounds. The consecutive endpoints are (1,1,0), (1,1,2r),
(2,2,2r+3), (2,2+2q,2r+3), (3,2q+3,2r+3), and (2p+3,2q+3,2r+3).
This remains meaningful at p,q,r=0.

The physical gaps at A are X_AC followed by the tail of X_AB; at B they
are X_BC followed by Y_AB; at C they are Y_BC followed by Y_AC. The
first event in each owner trace has physical gap zero, which is never
counted as an interval gap. The split layouts have second masks on the
entire preceding component, first masks on the entire following
component, and both at the common seam. A adds a first mask at its
initial leaf. Its first marked interval is therefore the entire first
component, and all subsequent intervals are adjacent gaps. The assumed
equality is exactly what realizes the first AB height.

## Module boundaries

* W19NestFirstGeometry: exact left/right/crossing maxima under arbitrary
  gap concatenation, with a shared seam and empty parts allowed.
* W19NestFirstClocks: actual ClockLegal word, exact endpoints for all
  three phases, and the finish-sensitive terminal handoff.
* W19NestFirstMarks: prefix/suffix/first-host order embeddings; exact mark
  ranges and adjacent masked height formulas.
* W19NestFirstIndexed: conversion of indexed presentations to the actual
  list-based owner certificate, using the actual gap of event a+1.
* W19NestFirstLayouts: general splitOwner and hostOwner, provided the
  physical owner projection equals the indexed layout.
* W19NestFirstTrace: exact three projections of the marker chronology and
  finite indexed-list decompositions at the initial/penultimate/seam leaves.
* W19NestFirstWord: specialization to a single synthesized event word;
  the three projection identities and CompleteClocks reference that word.
* W19NestFirst: assembly of all six exact profiles and the independent
  Certificate.sound conclusion over the same actual word.

Only a native source result with empty output and its audited declarations
count as verified. Consult each named module's results/<module>/audit-summary.json;
mere appearance on this plan does not assert that a pending build passed.
Even the complete certificate is a finite synchronous word, not a lifted
online Architect strategy, a triangle theorem, or Erdős 592.
