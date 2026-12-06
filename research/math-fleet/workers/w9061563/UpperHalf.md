# The upper half of an admissible set

Let (r\ge3), (N=(r+1)m), and let (A\subseteq[1,N]) contain no element dividing a sum of (r) strictly larger elements of (A), with repetitions allowed. Write (U=A\cap(N/2,N]) and (T=|U\cap(rm,N]|). We prove
[
(r+1)|U|-T\le rm+201r(r+1).
]
This is the mathematical argument for the exact reduction hypothesis `Erdos13.erdos_13.variants.general.R2.H4.R1.H1`. The upper cutoff on (r) in the catalog hypothesis is unnecessary. Lean verification is pending.

## Residues at the least surviving element

Work with a nonempty suffix (S) of (U), write (s=|S|), (a=\min S), and (T_S=|S\cap(rm,N]|). If (a>rm), then (s=T_S\le m), giving the bound exactly. A singleton costs at most (r+1). Otherwise (a\le rm) and there is at least one larger member. The residues (D) of those larger members in the cyclic group of order (a) have cardinality (s-1): all members lie in ((a,2a)). Zero does not belong to the (r)-fold sumset (rD), by admissibility.

Take the stabilizer of (rD), of order (h) and index (q), where (a=hq). The cyclic quotient can be identified with the residues modulo (q). Let (C) be the image of (D) in that quotient and let (c=|C|). The sumset (rC) is aperiodic, and is proper because (rD) is a union of stabilizer cosets missing zero. Kneser's addition theorem gives (r(c-1)+1\le |rC|\le q-1). Hence (rc\le q+r-2). Also (0\notin C), since (r) copies of zero would give (0\in rC).

## Three cases

* **Small index.** If (q<100r), delete (a) and repeat on the suffix. The integer (q) divides (a), but it divides no larger surviving element by (0\notin C). Consequently the same index cannot occur at two deletions. There are at most (100r) deletions, each costing at most (r+1) in the weighted count ((r+1)s-T_S).
* **Small stabilizer.** If (h<100r), each class contains at most (h) distinct residues modulo (a). Thus (r(s-1)\le rhc\le a+(r-2)h). There are at most (rm-a+1) surviving elements outside the terminal block. Adding the bounds yields (rs+(s-T_S)\le rm+r+1+(r-2)h).
* **Both large.** If (q,h\ge 100r), each occupied residue class modulo (q) contains at most ((N-a)/q+1) larger elements. Using real division gives
  [
  s-1\le (q/r+1)((N-a)/q+1)
  \le (1+1/100)(N/2+N/(100r))/r
  \le (9/16)N/r \le rm/(r+1).
  ]
  Here (q\le N/(100r)), (a>N/2), and (r/(r+1)\ge3/4). This yields ((r+1)s-T_S\le rm+r+1).

The losses from all deletions and the terminal case are bounded by (201r(r+1)). The empty initial set and an exhausted suffix satisfy the same bound. The argument proves the upper-half step only.
