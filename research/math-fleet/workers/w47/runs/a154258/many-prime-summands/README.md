# Many prime summands in Sun representations

The target is an elementary quantitative theorem about the original equation. For arbitrarily large inputs there should be logarithmically many distinct odd prime summands, even when both Fibonacci indices must also grow. The project already has a stronger paper-level positive-density theorem using second moments. This proof is intended for formal verification using finite combinatorics alone.

For an integer scale k, use k ordinary indices of the form 30k+3i+2 and k squared indices of the form 3k+3j+e. The offset grid is injective. Differences between the larger Fibonacci numbers exceed the entire range of the squared Fibonacci numbers. Choosing e=0 or e=1 fixes either parity of the input after an odd prime is added. Both Fibonacci indices exceed any prescribed threshold as k grows.

The central binomial coefficient gives the finite bound 2^d ≤ (d+1)π(2^(d+1)). Its prime powers are all at most 2^(d+1), and the binomial coefficient is at least 2^(2^d). Choose the prime cutoff X=2^(40k). The k² offset choices times the available odd primes give more than B(2X+1) pairs once k is large against B. At least one sum has more than B different pairs. Offset injectivity makes their prime summands distinct. This proves no assertion about every individual input.

The dyadic prime-counting implementation is awaiting the pinned kernel. The offset injectivity and exact fiber-to-prime argument are the next dependencies.
