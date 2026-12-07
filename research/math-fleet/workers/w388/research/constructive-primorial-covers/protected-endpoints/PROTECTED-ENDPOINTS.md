# Protected endpoints and actual primorial gap sizes

Fix a residue assignment at the first i primes, and leave m of the first k primes unassigned. Let q be the least unassigned prime. Suppose two surviving integers a<b have H=b−a, with at most m intervening survivors. Assume q²>H, m≥3, and 2 floor(H/q)<m−1.

An interior survivor h can be covered by the residue h mod p at a fresh prime p while preserving a and b unless p divides h−a or b−h. Each of the latter positive integers is smaller than q², so it has at most one prime factor at least q. Thus h has at least m−2 permissible fresh primes. Conversely, a given p can be forbidden at no more than 2 floor(H/q) interior sites, counting positive multiples of p from either endpoint. For a nonempty subset of at most m−2 interior survivors, its neighborhood therefore has at least its size. A subset of size at least m−1 meets the permissible sites of every prime and has neighborhood size m. Hall's theorem gives a distinct permissible prime to each intervening survivor. Assign each remaining fresh prime any class avoiding both endpoints. The full assignment covers the intervening sites and spares the endpoints.

This matching also has a direct constructive proof. Assign survivors and dummy slots arbitrarily to the m primes. For a forbidden assignment h↦p, there are at most two destination slots whose primes h cannot use and at most 2 floor(H/q) slots whose occupants cannot move to p. The current slot lies in both sets. Their union has at most 1+2 floor(H/q)<m elements, so an available transposition fixes h and its exchange partner. Each swap reduces the number of forbidden assignments.

The Chinese remainder theorem translates the two protected endpoints to consecutive units modulo the kth primorial P. A consecutive gap of length greater than 2 cannot cross a multiple of P, because the integers on both sides of that multiple at distance 1 are units. Thus it also occurs in the canonical sorted list in [1,P). The length 2 occurs there once P contains 2, 3 and 5. Take c=t(P/5) with 1≤t≤4 and c≡2 (mod 5). Both c−1 and c+1 are odd units in the required interval, and the even c separates them.

The verified assignment from math-work PR 422 supplies the fixed prefix rows. For each listed prefix the difference census enumerates pairs of consecutive-rank distance at most m+1 among the old surviving sites. It takes the union of their attainable differences after checking the numerical hypotheses above. Each reported count is a lower bound, and the first uncertified even length is a lower bound for the actual first missing length.

| Number of primes | Prime cutoff | Distinct realized even lengths | Every even length through | Largest realized by the prefix scan |
|---:|---:|---:|---:|---:|
| 300 | 1,987 | 2,719 | 4,424 | 7,800 |
| 400 | 2,741 | 3,886 | 6,344 | 11,408 |
| 500 | 3,571 | 5,234 | 8,324 | 15,300 |
| 1,070 | 8,597 | 13,678 | 22,572 | 42,008 |
| 10,070 | 105,533 | 247,605 | 394,004 | 725,076 |

An additional rank-window scan extended each sampled range to [−G,2G] and considered every eighth initial prefix. It found a gap of 42,014 for 1,070 primes and 725,122 for 10,070 primes. At the latter index the first 8,960 rows spare −28 and 725,094. The 1,110 intervening surviving sites receive distinct remaining primes starting at 92,761. Both new assignments in `rank-improvements.json` have undergone a separate ordinary-integer verification at every site after translation. Their largest covered widths are 42,013 and 725,121, respectively.

The ordinary-residue JSON, its generation and its earlier numerical benchmark attribution are at math-work merge 090ff2079821d3cb58b08751b06bb2fc5354cf6e. The retained code uses the Python standard library and NumPy for exact integer indexing. The asymptotic questions in Erdős 687(i) and 854 remain open. The native 7,799-site proof in PR 422 and the current finite spectrum computations have separate verification records.
