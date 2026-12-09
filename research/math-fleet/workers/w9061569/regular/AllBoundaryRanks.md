# Every exact lower-boundary order: all-field rank dichotomy

This is a corollary of the earlier projective-resonance theorem (6321641ccf30400d3e9eade210170f0cf4ccb9c6) and the new global excess-deficit theorem (3c0049348ef84f820a19fa5ef1fce9716c8b72eb). W103's original reduction and W18/G16's isolate identities retain their attribution.

Fix any positive integer k. For an integer d, set n=(d+k)^2 and N=n+d. Let G be any simple C4-free graph on N vertices of minimum degree at least d. For every field K and every diagonal matrix Q over K let r=rank_K(L+Q), where L is the zero-codegree leave. Uniformly for all sufficiently large d,

    r = Omega_k(sqrt(d)).

More precisely if the maximum degree D is not d+k+1, or if d+k+1 is odd, then

    r >= d/[3(2k+3)].

Proof. Unique codegrees give D(d-1)<=N-1 and Lambda+1<=N-d(d-1), where Lambda is the maximum leave degree. For sufficiently large d these imply D<=d+2k+2 and Lambda+1<=(2k+3)d. Put D0=d+k+1 and C=(Lambda+1)r. If C>=N-D-1, the linear lower bound follows directly. Otherwise the projective-resonance theorem gives even D, m=D(D-1)+1-N>=0, and N m<=(C+1)(D-1+m). At D=D0 the deficit is k+1. At D<=D0-1 it is negative for sufficiently large d, impossible. At D>=D0+1 it is at least k+1+2D0>=2d, whereas D-1<=2d. Thus C+1>=N/2, again giving the linear bound. If D0 is odd, the only remaining case D=D0 is ruled out by evenness of D.

In the remaining case D=D0 even we have exactly m=k+1 and degree spread at most h=k+1. These are fixed positive integers. Apply the global excess-deficit theorem to get r=Omega_{m,h}(sqrt(D))=Omega_k(sqrt(d)). The constants and threshold are uniform across fields and diagonal modifications. For A the adjacency matrix, rank_K(A²-H)>=r_min-1 for any diagonal H, where r_min is the least diagonal-completion rank, by A²=J+diag(g-1)-L.

This covers all exact boundary orders for every fixed k, without restricting the parity of d+k+1 or imposing a degree histogram. It is only a lower bound on ranks of hypothetical witnesses. It does not exclude high-rank witnesses, and hence is not the Erdős 552(ii) root statement.
