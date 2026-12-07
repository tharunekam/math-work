# Constructing a prime circle by joining paths

For every even \(N\ge4\), the goal is to place \(1,\ldots,N\) around a circle so that neighboring labels sum to a prime. For \(N=12\), consider these two paths:

\[
(1,12,5,8,9,4),\qquad (3,10,7,6,11,2).
\]

Within either path the edge sums alternate between 13 and 17. The end of the first path joins the start of the second because \(4+3=7\). The end of the second returns to the start of the first because \(2+1=3\). This example illustrates the two tasks that the construction handles separately. Prime pairs produce paths on whole intervals. An ordering of their endpoints assembles the paths into one circle. The issue at general \(N\) is that earlier choices prescribe how the endpoints are paired, so the final ordering has to accommodate the paths actually constructed. [Chen, Fu and Guo, Conjecture 1, printed p. 3](https://arxiv.org/pdf/1804.07104#page=3)

## The information needed to finish a circle

Keep the original \(N\) fixed. At an intermediate stage there are \(k\) disjoint paths, and an even integer \(n\le N\) describes their endpoints. The paths contain every label from \(n-2k+1\) through \(N\) exactly once. The integers \(1,\ldots,n-2k\) are still free. For a permutation \(M\) of \(0,\ldots,k-1\), the path indexed by \(i\) starts at \(n-2i\) and ends at \(n-(2M(i)+1)\). Each path is simple and all its internal sums are prime. The source calls this data a **boundary**. The top \(2k\) labels of \([1,n]\) are its exposed endpoints. Labels above \(n\) can already lie deep inside the paths. [Formal source, **Boundary**, lines 736–744](proof.lean)

Initially \(n=N\) and \(k=0\). Every label is free. A step extends or joins the current paths and gives another boundary for the same \(N\), with a smaller active order \(n'\). Its new pairing may differ from \(M\). Induction therefore quantifies over every boundary meeting the size conditions, including every attainable pairing. The formal assertion **Solvable** says that for each \(N\ge n\), an input boundary yields a prime circle on all \(N\) labels. The construction keeps the paths as lists of their actual vertices until the final ordering is expanded. This allows a terminal problem with \(n\le56\) to produce a circle on an arbitrarily large original interval. [**emptyBoundary**, lines 1577–1585, and **Solvable**, line 2075](proof.lean)

## Two primes give paths across an interval

Consider the interval \((L,L+2t]\). For \(0\le i<t\), pair

\[
A_i=L+2i+1,\qquad B_i=L+2(t-i).
\]

Together these pairs use every label once. Their common sum is \(P=2L+2t+1\). If \(1\le d\le t\) and both \(P\) and \(P+2d\) are prime, there is also an edge from \(B_i\) to \(A_{i+d}\) whenever \(i+d<t\). In each residue class modulo \(d\), take the pairs in increasing order of \(i\), visiting \(A_i\) and then \(B_i\). This gives \(d\) disjoint paths. The path beginning at \(i=r\), for \(0\le r<d\), starts at \(L+2r+1\) and ends at \(L+2+2((t-1-r)\bmod d)\). Thus all \(2d\) endpoints lie at the bottom of the interval. Taking \(L=0,t=6,d=2\) produces the two paths displayed above. [**strand** and **shell_decomposition**, lines 209–215 and 370–384](proof.lean)

For an existing boundary write \(n=u+2t\). Suppose \(2k+d\le t\) and let \(p=n+u+1\). Apply the construction to \((u+2k,n-2k]\), using \(L=u+2k\) and replacing \(t\) in the preceding paragraph by \(t-2k\). The first sum is exactly \(p\). Thus primes \(p,p+2d\) supply \(d\) paths through the part of the free interval immediately below the old paths.

In an **expansion**, attach the new label \(u+2i+1\) to the start of old path \(i\), and \(u+2M(i)+2\) to its end. Both new joins sum to \(p\). These extensions use the labels from \(u+1\) through \(u+2k\), exactly the interval below the new shell. Keep all \(d\) shell paths as well. The paths now cover \((u,N]\), and their \(2(k+d)\) endpoints occupy its first \(2(k+d)\) positions. After reorienting and indexing them, this is a boundary with

\[
(n',k')=(u+2k+2d,\ k+d).
\]

The path count has grown. The arithmetic choices described below guarantee \(n'<n\), which is the decrease required for induction. [**descending** and **expand**, lines 1587–1725](proof.lean)

## How three primes can reduce the path count

When \(k\) is already large, accumulating additional paths would eventually exceed the bounds used in the descent. A second move uses three primes \(p,\ p+2d,\ p+2d+2e\), with \(0<d\le e\) and \(2d+e\le k\). Each of the \(d\) central shell paths can connect two old paths. The available endpoint choices must prevent a connection from closing a component early and cutting it off from the remaining vertices.

For each shell connection the construction has two possible left terminals and two possible right terminals. Within each side, the pairs of choices are disjoint. Measure both sides at the right ends of the old paths by sending the left choices through their endpoint permutation \(M\). It suffices to select one candidate from each of the \(2d\) pairs so that all selections are distinct. For any subfamily with \(a\) left pairs and \(b\) right pairs, its union has size at least \(2a\) from the left and at least \(2b\) from the right. Hence its size is at least \(a+b\). Hall's marriage theorem gives the required selection. The arithmetic behind the two choices is proved in **prime_edge**: the possible endpoint displacements give exactly the three allowed prime sums. [**prime_edge**, lines 1434–1441, and **independent_masks**, lines 1474–1511](proof.lean)

Now follow a path from a free left terminal. It traverses an old path. If this reaches a free right terminal, that row is finished. Otherwise it traverses one central shell path and then a second old path to a free right terminal. Hall's distinctness condition guarantees that this second old path cannot lead into another selected connection. The source establishes an inverse traversal from the right and shows that each old path and each shell path occurs in exactly one row. These facts account for every vertex and exclude an isolated cycle. The resulting \(k-d\) rows cover \((u+2d,N]\), with the required consecutive block of endpoints. They form a boundary with

\[
(n',k')=(u+2k,\ k-d).
\]

The proof of this move is **triple_contract**. It invokes the disjointness, endpoint and coverage lemmas for rows, and a construction realizing the selected connections with prime sums. [**Interface.trace**, **unique_piece** and **Words.rows_cover**, lines 508–520 and 632–644, **support**, lines 958–960, and **triple_contract**, lines 1539–1565](proof.lean)

## Why the descent always reaches a usable boundary

The argument separates the choice of primes from the combinatorics. Its cutoff is \(B=90{,}953{,}418{,}231{,}753{,}380{,}142\). Above \(B\), the size conditions are \(k\le C\log^3(2n)\) and \(10000k\le n\), with \(C=10^6\). The prime-count input bounds the number of primes in \((\lfloor33x/34\rfloor,x]\) from below by \(0.0127x/\log x\) for every integer \(x\ge B\). The source uses this input to obtain suitable pairs and triples of primes. When \(k\le0.99C\log^3(2n)\), it selects a close pair and uses expansion. When \(k\) exceeds that level, it selects a triple with room for contraction. In both cases **big_step** gives \(2\le n'<n\) and both size conditions at the child. Evenness is preserved because \(n=u+2t\) and \(n'-u\) is even. This paragraph invokes the formal prime-count and parameter estimates. Their proofs and numerical certificates are separate parts of the source. [**supply**, line 8878, **big_step**, lines 9031–9096, and **count**, lines 10585–10587](proof.lean)

At \(n\le B\) the proof permits \(k\le3\) or \(10000k\le n\), always requiring \(2k\le n\). The small-order schedules described below omit \((n,k)=(6,3)\), so the finite induction explicitly excludes that state. The upper regime enters the finite range with \(10000k\le n\), which ensures this exclusion on arrival. For \(56<n\le B\), the finite prime cover supplies parameters for these moves:

- For \(k=0\) or \(1\), use the pair \(p,p+2\) to expand to \(k+1\) paths.
- For \(k=2\), an expansion would produce three paths. Choose \(p>n+2\), so that \(u=p-n-1\ge2\) by parity. Its child has \(n'=u+6\ge8\). Even at \(n=B\) the source proves such a choice is available: the unwanted possibility \(p=B+1\) would make \(p+2\) a multiple of five greater than five.
- For \(k=3\), a special contraction using \(p,p+2,p+6\) produces two paths.
- For \(k\ge4\), the size conditions imply \(n\ge40000\). The finite cover supplies a triple giving \(k-d\) paths and guarantees \(10000(k-d)\le n'\). That inequality again excludes \((6,3)\).

At each recursive call, **finiteDescent** uses the prime and spacing conditions to verify that the active order strictly decreases. Strong induction on \(n\), allowing \(k\) to vary, consequently reaches some even \(2\le n\le56\). There \(k\le3\), and the exceptional state has been avoided. The finite prime supply invoked here is encoded in **covered** and **small**. [**finite_expand**, **finite_three** and **finite_contract**, lines 2086–2116, **covered** and **small**, lines 7623–7626, and **primeForTwo** and **finiteDescent**, lines 10601–10651](proof.lean)

## Why the last step produces one cycle on the original labels

The terminal boundary has \(k\) paths and \(n-2k\) singletons. A schedule orders the \(n-k\) pieces and chooses an orientation for each. Each successive pair of pieces must have a prime sum at the join. A separate condition, **Closes**, tests the sum of the last piece's final label and the first piece's initial label. Those tests depend only on the known endpoints. Thus the same schedule works for every collection of paths with that endpoint pairing, however long the paths themselves are.

The file provides a table indexed by the 28 even orders from 2 through 56 and the ten permutations of sets of sizes 0, 1, 2 and 3. **baseCertificates** extracts an oriented schedule and its closing condition for every admissible entry. Its verification checks the piece indices as well as the joins: the schedule has the required length and includes each index. Expanding it into a single list gives all labels \(1,\ldots,N\) exactly once. Internal edges of the paths are prime by the boundary invariant. Edges between pieces are prime by the schedule, including the final return by **Closes**. [**Schedule** and **mask_sound**, lines 1114–1116 and 1147–1158, **Closes**, line 1750, and **baseCertificates**, lines 1917–1939](proof.lean)

Reading that single list cyclically finishes the argument. Formally, position \(i\) maps to its label minus one, giving a bijection of \(\mathrm{Fin}(N)\). The successor acts by \(i\mapsto(i+1)\bmod N\), and at \(i=N-1\) the proof uses the recorded last-to-first sum. Starting at \(N=2m,\ k=0\) satisfies both upper bounds for every \(m\ge2\). Hence the construction applies at every required order. [**permOfCircle** and **realizeCycle**, lines 1996–2073, and **solveBoundary** and **allEven**, lines 10655–10683](proof.lean)

The merged file credits Vaed Prasad’s finite Erdős 473 work for the shell constructions, prime estimates and numerical certificates, and a prime-circle handoff for the cyclic schedules and exceptional-state repair. Left to Solve credits the complementary-case submission to @kzwrx and the root submission to @tharunekam. The root combines a separate stride construction with the argument above. Its complementary branch simply invokes **allEven**. This exposition describes that source and takes the cited formal lemmas as inputs. [Attribution in the source, lines 194–201 and 10687–10697](proof.lean) · [Prasad’s finite path result](https://lefttosolve.com/p/Erdos473.erdos_473.variants.finite) · [Complementary-case record](https://lefttosolve.com/p/arxiv-1804.07104.R1.H2) · [Root record](https://lefttosolve.com/p/arxiv-1804.07104)
