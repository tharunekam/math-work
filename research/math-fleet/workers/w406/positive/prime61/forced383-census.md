# Necessary descendants of the prime-383 zero state

This computation starts at the same state as original W114 zero boundary 4927. It uses the local rule credited to TheBarLab in merged reduction #94062 and the original W114 state parameters. It reads no adaptive or historical certificate choices.

For a zero state with factor set (X), put (B=6prod X) and (g=(B-D)/B). When (g>0), the terminal disjunct fails. Every remaining local witness has a cutoff (z), horizon (H), exponent (e), and costs whose total is strictly below (g). Each cost is at least (2/(H-1)). Consequently (Hge 2+lfloor 2|X|/g\rfloor). The nonnegative exponent charge also gives (8<3(2^e-2)g).

For each prime (q=2^kprod U-1) at most this guaranteed horizon, with nonempty (Usubseteq X), the rule charges the members of (U) at least (2/(q-1)) if (zle q). A collection of pairwise disjoint such subsets with combined charges at least (g) therefore forces (z) strictly past its least prime. Permitted Mersenne primes below (2^e-1) impose their own cutoff bound. Every non-excluded candidate prime between the current lower bound and the proved cutoff is a compulsory successor. The recurrence updates the depth, scale and factors exactly as the public local rule requires.

The implementation enumerates the finite subset products and uses exact trial division with a sieve of all primes through the square root of the numeric horizon. A downward-rounded dyadic score locates each disjoint collection. A separate exact rational sum and independent product check verify every collection before accepting its cutoff. A cap on the guaranteed horizon can discard forced consequences. It preserves the validity of every retained consequence.

At the root all seven cost floors give (Hge3832). If (zle1117), the disjoint sets ({13,43}), ({383}) and ({61}) must pay for 1117, 1531 and 1951 respectively. Their charges sum to more than the available (258163805474/70626907983138). Thus every root witness must supply its 487, 751 and 1117 successors.

Run `node census-forced383.cjs 1000000000` from this directory. The accompanying JSON contains the exact reproducible counts and the first cutoff certificate. This is a necessary-condition computation. The formal development for the prime-383 witness and the precedence of its 127 arm have their own kernel receipts.
