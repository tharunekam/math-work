# Small marks on every member of an infinite marked Pell family

Take the explicit $B=2$ family from [RationalRays.md](../coprime-shape-rays/RationalRays.md). The integer sequence $t_0=0$, $t_1=3$, $t_{n+2}=34t_{n+1}-t_n+4$ gives the primitive coefficient triple
$$
 a_n=(6t_n+1)t_n,\quad b_n=(12t_n+3)t_n,\quad c_n=(6t_n+1)(4t_n+1).
$$
Every positive index gives positive distinct coefficients and always has the mark $x=24$. The first nondegenerate member is $(57,117,247)$. In this family, the two other factors at 24 are $(12t_n+1)^2$ and $(24t_n+5)^2$; the middle square is supplied by the defining Pell equation.

**Uniform conclusion over every integer index.** If $1\le x\le262,144$ is marked on any member, then $x+1$ is an integer square. If $x\ne24$, the index must be divisible by $412800600820062448629833894096400$. The stronger height-specific constraints give
$$
 |n|\ \ge\ 1624609788575421371578601676927909912000
$$
for any nonzero index admitting any such second mark. Thus for every positive index strictly below that bound the **full** positive list through 262,144 is exactly $[24]$. There is no restriction here on the size of the coefficients.

**Proof of the finite certificate.** For a modulus $m$, the two consecutive values $(t_n,t_{n+1})$ evolve by an invertible affine map modulo $m$. If they take $(0,3)$ again at period $L$, the values repeat for every index in both directions. At each residue of $n$ modulo $L$, test whether the cubic value from the three displayed coefficients is a quadratic residue modulo every retained $m$. Any actual integer square must pass every test.

At $L=27,720$, the 78 retained prime or prime-power moduli leave exactly 511 values of $x\le262,144$, namely $x=s^2-1$ with $2\le s\le512$. For the permanent input all 27,720 index classes survive. For 500 of the other inputs only class zero remains, and for the last ten there are two classes each. Even at this stage every second mark requires $13,860\mid n$. The degenerate index zero has cubic $x+1$, so this method necessarily retains its residue class for each surviving height.

For each surviving $x\ne24$, repeat at 25 periods $27,720k$ using all retained prime moduli up to 20,000 and the specified small prime powers. At each period $L$, if $S_x$ is its set of permitted residues, every actual index is divisible by $g_{L,x}=\gcd(L,S_x)$. Take the least common multiple of these necessary divisors at each fixed height. The gcd of those results is the common divisor in the statement. The minimum height-specific divisor occurs at $x=135,423$ and gives the numerical lower bound. This procedure requires only the indicated periods individually; it does not iterate to that lower bound. The fine bounds for all 510 secondary heights are in `wide-index-conclusion.json`.

The 65,536-height version was checked separately using periods based on 2,520. An independent implementation computes the orbit as $(U_n-3)/24$ from $(3+\sqrt2)(17+12\sqrt2)^n$, retaining $(U_n,V_n)$ modulo $24m$ before dividing, including for even moduli. Packed integer bit sets independently recompute the full first sieve. The additional periods are checked using modular matrix powering and residue-vector evaluations. Both implementations use exact arithmetic. The five kernel-checked identities in `PellIndices.lean` verify the polynomial and recurrence representations; the finite congruence elimination is an independently replayed computation.

To verify the archived result, run `python index_bundle.py unpack`, then `python verify_wide_indices.py wide` with NumPy. The source of the primary computation is provided in `pell_indices.cpp`, `refine_index.cpp`, and `index_filter.hpp`. Regeneration uses `python index_bundle.py generate` once the two executables are compiled with C++20.
