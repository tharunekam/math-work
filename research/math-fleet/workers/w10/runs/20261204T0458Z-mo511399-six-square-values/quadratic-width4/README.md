# The fourth group shell on the Sadowski conic

Let $s^2=33t^2+46t+17$ with $t$ a positive integer and $s$ an integer of either sign. Let $b=12t+7$ and $c=12t^2+19t+8$. On $y^2=(x+1)(bx+1)(cx+1)$ use the three signed generators $P,Q,R$ from the earlier Sadowski calculation. Their respective $x$-coordinates are $0$, $4t+1$ and $(21t+13+3s)/2$. The exact signs of their $y$-coordinates are included in the generation script.

For all 25 ordered triples $(m,n,k)$ with $|m|+|n|+k=4$ and $k>0$, and for each rational two-torsion translate (including the identity), the $x$-coordinate of $mP+nQ+kR+T$ never gives a positive integer at these parameters. Simultaneous negation of all three coefficients preserves $x$, including after addition of $T$. This statement covers this group shell; additional group elements and specialized curves with additional generators remain possible.

The calculation uses rational slope $v=M/N$ on the conic through $(4,27)$, including its tangent and the point at infinity. Direct group addition on the monic model produces primitive integer polynomials for every coordinate. Each compressed per-chart record gives their coefficient arrays in descending order, the resultants in both affine charts, the resulting denominator-height bound, and the exact specialization counts. The code evaluates at both $(4,27)$ and $(4,-27)$. Every remaining homogeneous degree is positive.

Separate computations reproduced both absolute resultants for every chart modulo enough distinct primes to exceed the Sylvester–Hadamard bound, reproduced the height thresholds, and enumerated the admissible signed integral parameters through $(33t+23)^2-33s^2=-32$. The original monic group law and the homogeneous polynomial quotients agree at all 8,848 distinct chart-specialization pairs inside the respective checks. None gave a positive integer. The comparison found no pole in those evaluations.

The source dependencies and their SHA-256 digests are recorded in the summary. With Python and SymPy, run the following commands from this directory. Checkpoints are skipped when already present. Freshly empty output directories should preserve the same sibling dependency layout.

    python -B check_shell.py --controls
    python -B check_shell.py
    python -B audit_shell.py 0 25
    python -B modular_resultants.py
    python -B summarize.py

The per-chart gzip headers use a fixed timestamp. Runtime logs contain measured timings, which can vary. A separate symbolic Bézout check of the four largest-coordinate charts stopped at its 170 CPU-second limit and produced no certificate. The completed modular reconstruction certifies the 200 absolute resultants used in the height bounds.
