# Fixed-point propagation of all possible single-A rosters

Scope: the 200 surviving connected Y-anchor cases from the exact mandatory single-A roster census in PROOF.md and RECEIPT.md. This is a conditional necessary-condition argument, not the unrestricted MO 460505.

For each universal a whose five pair-A labels are represented, let X_a be the known and candidate positives outside A and outside the union of the five fixed pair hosts through a. Each actual positive in X_a lies on a single-A residual host through a. Enumerate every admissible roster {a,x,y,z} with x,y,z in X_a by the exact same span, four-cap, intersection, and compulsory ownership conditions in PROOF.md. In particular, enumerating span(a,x,y) for all distinct x,y in X_a covers every actual single-A host. Record its three non-A shorts as an unordered triple. These triples determine the host uniquely. No assumption about compatibility of different triples is made here.

Each a has exactly twelve residual hosts: the five pair-A hosts through it and seven single-A hosts. Equivalently, universality makes it share one residual host with each of the 36 other positive points, and each residual host through it contributes exactly three other distinct positives. Its five pair hosts supply fifteen such incidences; the seven single-A hosts supply the remaining 21. The 21 non-A positives in these seven rosters are distinct because distinct hosts cannot meet in two shorts (their secant nonshorts would have two owners).

Let C' initially be the relaxed T domain C of PROOF.md; F remains fixed. At each round, for each applicable a, retain only triples wholly contained in F union C'. Let S_a be the union of their non-A members. Every actual selected positive outside the pair hosts through a must be in S_a. Hence:
1. if a known positive in X_a is absent from S_a, reject;
2. if |S_a|<21, reject;
3. delete from C' every candidate in X_a absent from S_a.
Apply all deletions synchronously, then reject if |F union C'|<37 or some fixed pair host has fewer than four available points in F union C'. Repeat until a round makes no deletion. Induction shows that no actual selected T can be deleted; every failure is a valid obstruction. Finite termination follows from strict domain decrease on every nonterminal round.

Independent enumeration on all 200 input records: Python enumerates each distinct span and complements of its required shorts; C++ independently constructs the spans from trit arithmetic and bitsets and enumerates the three non-A shorts directly. Both retain exactly the same number of initial roster triples in each case and agree on every scientific record including initial domain, round count and final domain size. They reject 2 cases by disappearance of a mandatory known short and 58 by a deficient fixed pair-host slot. Exactly 140 remain at this level, all from normalized connected rows 1 (14 records), 2 (10) and 5 (116). Every other normalized row is excluded. There are no deferred cases.

In conjunction with the predecessor 502-case pair-roster bound, at least 362 of those 502 are excluded. The exact intersection with the previous pair-roster survivor set may be smaller; do not claim every one of these 140 passed that previous relaxation.

Executed source and output hashes (SHA-256):
    d9c1aca3fda84b1dc43ba391182a4011950ea5d1c9fa5eee67ea0cf8f3fbc4db propagate.py
    c32a68dd4731266f3c8b1dfd45e51be31d05c456aad48a551b4a560a19278c52 make-prop-replay.py
    18220f134048a4237893108d27118a484c0f9da796dc80afefb8399c66aa0ef6 prop_replay.cpp
    62e4190d49bff9e1adff1daf930ce17ed4b497e2aa7ce18416e5228df5e5bff0 prop-replay.log
    78a84249b9d3e388709596fa8391a4293585afe928ff4b43108043965996ca16 prop-0.log
    0ec3ac5b02ca45462f3eaf4ce34a4d6032b33720ca5381f538b9a959291cef45 prop-1.log
    3349c9762cccd0cec366c736eb5380c2837b5d9782077dc56aa9bf7086882f54 prop-2.log
    47572e6d8b74961752f3e6744c8d0805a0341e20dd15835d39c98e0b189dd82a prop-3.log

Commands after reproducing RECEIPT.md: python make-prop-replay.py; g++ -O3 -std=c++17 prop_replay.cpp -o prop_replay; ./prop_replay > prop-replay.log 2>prop-replay-summary.log; four disjoint SHARDS=4 SHARD=i python propagate.py runs. The comparison of all 200 normalized output records succeeded with zero differences. No root proof, Lean checker acceptance, or upstream submission is claimed. The next scientific step is simultaneous residual-host roster selection and free-T completion on rows 1,2,5.
