# OEIS A059958, the 23-factor witness

The registered H2 is the closed Boolean equality `RecordSearch.reject RecordSearch.cap RecordSearch.allowed 24 1 = true`. Its parent has proved that the equality excludes 24-prime supports for every `m(m+1)` with positive `m ≤ 567969628457303709`.

The search chooses 24 increasing primes from the registered list through 1201. After each choice it prunes when the least possible remaining product would exceed `w(w+1)`. At a full product `P`, it checks that `4Pq+1` is nonsquare for every positive `q ≤ w(w+1)/P`. The quotient at the first 24 primes is only 13. A separate enumeration will verify the input and count every checked candidate. The Lean proof must establish the registered Boolean equation and pass the current upstream kernel and axiom checks. The initial direct kernel computation is an unverified trial.

Upstream base `d6a95d9db605f422997542f66ec56621c49622c6`. Parent module `OMAReductions.R_oeis_a059958_R1_H2_R1`. The registration credits @anywheredoor's prior mathematical work.
