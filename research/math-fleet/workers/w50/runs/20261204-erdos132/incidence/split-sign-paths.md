# Arbitrary-slack sign-class path bound

Extends the independent equal-product argument at b617fb2107ec264bf4e6668705578ecfcfc801e8. All hypotheses are normalized split charts in an unramified binary DVR with 2 as uniformizer and residue F2. The normalized product of the directed steps at one physical label and split is a common unit D. Let K bound every pair's grade, k be the fixed grade, and r=floor((K-k)/2)+1. Assume r>=2. Put M=2^r and q=M/4.

**Theorem.** For each fixed split of a single physical distance the edges can be partitioned into q sign classes, each a union of paths on at most M vertices. Thus if the label occurs in S splits,
    m(d) <= S*q*(n-ceil(n/M)),
and in particular
    4*m(d) <= (M-1)*S*n.
This strictly improves the earlier degree-only bound for every slack >=2. At slack 2 or 3 it recovers 4*m_split<=3n; at slack 4 or 5 it yields 4*m_split<=7n; at slack 6 or 7 it yields 4*m_split<=15n. Slack zero or one has the stronger matching bound already recorded.

Proof: classify an undirected edge by its normalized first chart residue modulo M up to sign. There are exactly M/4 classes: the M/2 odd residues have no fixed point under negation for M>=4. Within any class, two distinct neighbors of a site cannot have identical outgoing first residues, since the normalized second residue is D divided by the first. Such an equality gives chord grade >=k+2r>K. Thus at most two neighbors are possible, and along any simple oriented path all first normalized steps agree modulo M (opposite adjacent oriented residues would give the same impossible two-step chord). The second normalized residues also agree. A simple path of M edges would have distinct endpoints congruent in both coordinates modulo M, again impossible. Any cycle has length divisible by M, since the normalized first steps are units and all agree modulo M, and must have length <=M because longer cycles contain a simple path of M edges. If it had length M, let (a,b) be its first normalized step. Each (u_i,v_i) has u_i v_i=ab and agrees with (a,b) modulo M in both components. Therefore
    a v_i+b u_i-2ab=-(u_i-a)(v_i-b) == 0 (mod M^2).
Sum over the cycle and use closure in both coordinates. This forces M^2 | 2M ab, impossible because ab is a unit, M is a power of 2, and M>=4. Hence no cycles. A class has at least ceil(n/M) path components including isolated vertices, and no more than n-ceil(n/M) edges. Summing gives the first bound, and replacing ceil(n/M) by n/M gives the second.

This proof also gives a necessary integer test for a hypothetical one-rare configuration: each positive-grade physical label must satisfy S*q*(n-ceil(n/M))>=n+1 (for r>=2). It is a per-label necessary condition, not a sufficient geometric realization test.

The standalone Lean declarations cover the exact congruence factor, cyclic sum identity, sign representative and component/class arithmetic. Formal graph partition and unramified DVR transfer remain separate obligations. The exact independent replay examines every actual equal-norm label and every fixed split in the same deterministic Q(sqrt(-7)) sample as the prior split-cut checks. No claim of unrestricted root solution or canonical proof.
