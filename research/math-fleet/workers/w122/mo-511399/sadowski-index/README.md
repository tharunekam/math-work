# Small square inputs on the entire positive Sadowski Pell family

Christopher Sadowski's family has coefficients $1,12t+7,12t^2+19t+8$ for positive integral parameters $(t,s)$ with $s^2=33t^2+46t+17$. The five known marks are $t$, $4t+1$, $(21t+13\pm3s)/2$, and $(16t^2+20t+5)(144t^3+276t^2+157t+24)$. They are Sadowski's result, recorded in the [original question](https://mathoverflow.net/questions/511399) and the W10 five-mark verification. The all-index proof finds exactly eleven occurrences through input 100,000, all among those known five. The exact table and proof are in [AllIndices.md](AllIndices.md).

Every positive parameter occurs in one of the two rows below, at some nonnegative index $j$. A modular square sieve gives the following necessary conditions, valid for **all** indices on both infinite orbits.

| Seed $(t,s)$ | $j\bmod2520$ | Only possible inputs $1\le x\le100{,}000$ |
| --- | ---: | --- |
| $(4,27)$ | 0 | 4, 8, 17, 89 |
| $(4,27)$ | 1 | 9,932, 18,704, 39,729 |
| $(47,274)$ | 0 | 47, 89, 189, 911 |
| Either seed | All other classes for that seed | None |

An entry is necessary at every index in its residue class. A direct check of the first 128 indices in each orbit recovered precisely the eleven listed occurrences, all among the original five marks. The ten distinct allowed input values leave 99,990 positive inputs through 100,000 excluded on the entire family. The [index lift and elliptic height bound](AllIndices.md) exclude every later occurrence for the listed values.

## Exhaustion of the positive parameters

Put $U=33t+23$, $V=s>0$. Then $U^2-33V^2=-32$ and $U\equiv23\pmod{33}$. The unit $1057+184\sqrt{33}$ preserves this congruence. Multiplying by it gives
$$
(t',s')=(1057t+184s+736,\ 6072t+1057s+4232).
$$
The inverse gives $U'=1057U-6072V$ and $V'=1057V-184U$. If $V\ge1042$, then $33V^2>32\cdot1057^2$ implies $U'>0$. Also $V'>0$ since $U<\sqrt{33}V$ and $1057>184\sqrt{33}$. The inequality $(33\cdot184^2-1056^2)V^2>32\cdot184^2$ gives $V'<V$. The reduced $U'$ is positive and $23\bmod33$. It cannot equal 23 since $t'=0$ would give $V'^2=17$. Descent reaches $1\le V\le1041$. An integer-square scan on this interval gives exactly $(t,V)=(4,27),(47,274)$ subject to $t>0$. Thus these forward orbits cover every positive parameter.

## Finite computation with unbounded index

For each selected odd prime $p\le4000$ the recurrence returns modulo $p$ to its starting state after a period dividing 2520. For each $x$ the product $(x+1)((12t+7)x+1)((12t^2+19t+8)x+1)$ must be a quadratic residue, including zero, modulo every such $p$. The Python implementation intersects masks of allowable indices modulo 2520 for each fixed input. The independent C++ replay reverses the iteration: for each fixed index class it eliminates input residues. It reconstructs the orbit using $t_{j+2}=2114t_{j+1}-t_j+1472$ and checks the initial two $t$ values repeat after 2520 steps modulo each prime.

Run the following commands in this directory, using Python, NumPy, SymPy and a C++17 compiler.

```sh
python sieve.py --x-limit 100000 --seed 4 --output seed-4.json
python sieve.py --x-limit 100000 --seed 47 --output seed-47.json
g++ -std=c++17 -O3 -Wall -Wextra -Wconversion verify.cpp -o verify
python replay.py ./verify
```

The JSON files retain all primes, orbit periods, cumulative exclusions, final index classes and directly checked hits. [Seed 4](seed-4.json) · [Seed 47](seed-47.json) · [Independent replay](replay.log).
