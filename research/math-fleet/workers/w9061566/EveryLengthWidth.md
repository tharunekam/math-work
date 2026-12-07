# An explicit width lower bound at every digit length

Let A be an asymptotic basis of order two. Suppose its ordered sum counts are globally bounded by M. Write s=⌊log₂ M⌋ and let N₀ be a cutoff for coverage by A+A. Let b≥2. Suppose a low-to-high nondeterministic digit program of width W≥1 recognizes A on base-b inputs of length n with leading zeros. The program, its start state and its transition sets may all depend on n. Then, whenever bⁿ≥2N₀ and k=⌊n/(s+2)⌋≥s,

    b^k ≤ 2^{s+1} M · W^{2(s+1)}.

This forces exponential width separately at every sufficiently large length. In particular, subexponential width along any unbounded sequence of lengths is incompatible with a finite representation cap.

To see the effect of a length that is not divisible by the group size, let g=s+2. Append forced most significant zeros until the program has g(k+1) digit layers, using an existing state at each added boundary. The accepted integers and width stay the same. Group consecutive runs of k+1 transitions into a single radix-B block, B=b^{k+1}. The new program has g−1=s+1 intermediate boundaries. Its accepted set still covers A below bⁿ and is contained in A. Counting ordered pairs representing the integers in [N₀,bⁿ) and applying the finite program inequality gives

    bⁿ ≤ 2 W^{2(s+1)} (2B−1)^s M
       ≤ 2^{s+1} W^{2(s+1)} b^{(k+1)s} M.

Since n≥(s+2)k and k≥s, we have (k+1)s+k≤n. Cancel b^{(k+1)s} to obtain the stated inequality. If A had only an eventual cap, taking the maximum of that cap and its finitely many earlier counts gives the global M needed here.

The finite-width argument is distinct from assumptions about computability in other models. The unresolved task is to rule out a basis of exponential digit-program width with bounded ordered sum counts, or to derive a further structural constraint directly from the additive-basis hypothesis.
