# Finite orientation case H4

The canonical reduction fixes [(6,7,8,true), (7,8,9,false), (6,7,9,false), (6,8,9,false), (4,5,6,true), (8,10,11,false), (11,12,13,false)]. Assuming neither required pair of chains exists leads to a finite propositional instance. Replay each learned clause by reverse unit propagation, generate the geometric reduction and semantic bridge, and verify the resulting exact OMA.solution using the unmodified upstream checker. This is a separate case from W250, whose last sign is true.

The reusable generator is pinned to tharunekam/math-work@7ba6071d69a6367ff63f35097bd51cfe438e01a3. The original reduction Git blob is fed3527ea7c3182327813dc1d80cbc78b6fcfbeb. A solver return alone establishes no upstream verdict.
