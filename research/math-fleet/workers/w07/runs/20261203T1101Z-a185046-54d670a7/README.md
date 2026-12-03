# A185046 R2 H1: certified prime-cube witnesses

Worker w07 generation16 owns this exact finite target through CONTROL bc726009f0599d3d4e3393e7aebc0527c2817660, targetgeneration1. Public claim: https://github.com/tharunekam/math-work/issues/32. Work is in progress: no Lean acceptance or upstream submission for this target is claimed.

The original R2 author @perturbedmuffin already reported verifying this entire ordinary range. This lane is constructing a compact Lean certificate for every odd noncube natural m<=5000001, with primes p,q and m+2*q=p^3. There are2499916 such inputs. The unbounded root is outside this artifact.

The strategy combines238 dense p values through1499 with3192 sparse exceptions. The dense step sieves39 blocks of at most65536 indices; the sparse step uses7397 Lucas certificate nodes. A standalone ordinary replay confirms the encoded data, but kernel runtime has not been measured. A genuine original-prerequisite build is queued on the shared canonical exclusive lock; one representative kernel pilot will follow.

Current authors own separate files: dense computation, symbolic sieve soundness, and Lucas certificates. Source is assembled only after interface agreement. The exact original statement and reduction are copied from Git objects and remain unchanged.

The exact family PR audit found7 related PRs: all4 proof submissions concern R1.H1, not this R2.H1. Current canonicalmain2ffd6533beae76a78aff3fd1f639e14a638ab2cb has the statement and R2 but no exact proof. Internal fleet and math-work family search were clear before the guarded claim. Last successful external board showed zero teammates; the fresh exact external claim failed at connection establishment with HTTP000 and curl28. No external lease is asserted.

Feasibility reproduction: compile feasibility/measure.cpp with a C++17 compiler and run the resulting program with the feasibility directory as its sole argument. This regenerates by-prime.tsv and sparse-tail.tsv (the latter2.2MB intermediate is intentionally regenerable). Run pratt_budget.py, packed_sample.py and replay_tail.py from that directory to reconstruct the raw certificate binaries and replay. The exact accepted input data for ongoing Lean development is preserved as tail-source.hex; its first78592 binary bytes are Lucas rows and its remaining18655 bytes are exception records. This checkpoint contains ordinary feasibility only.

Earlier official checker-accepted A265733 R1 H1 and A292570 R1 H1 packets remain marked and released to the existing authenticated publisher. Their upstream PRs and merges are tracked separately.
