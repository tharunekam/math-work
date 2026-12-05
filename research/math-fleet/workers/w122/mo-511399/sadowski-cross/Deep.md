# Transfers across 200,002 positive Sadowski fibers

The two positive Pell orbits with seeds $(4,27)$ and $(47,274)$ each supply indices 0 through 100,000. Across all 200,003,000,010 ordered choices of distinct receiving and donating fibers and one of the five donor marks, the only square-producing transfers are the 200,002 directions of a known equal-index coincidence. The upper conjugate on the first orbit equals the lower conjugate on the second. Each receiving curve already counts this mark.

Two independent index-loop orders agreed on the full 2,520-by-2,520 modular grid for all 20 orbit/mark orientations. Its [compact residue sets](residue-classes.json) left 69,850,807 cases in the positive index box after known-equality removal. Additional primes eliminated all of them in both a vectorized Python scan and a separate C++ scalar recurrence. [Model counts](deep-100000.json) · [Independent C++ output](deep-check.log) · [Independent grid output](grid-check.log).

The [Lean source](OrbitOverlap.lean) checks the known mark equality and strict interlacing of positive parameter orbits. [Core Lean 4.33.1 output](lean.log).
