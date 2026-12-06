# Long zero gaps and the rank of successive coefficient blocks

Let c be the coefficients of a putative flat scalar stationary digit product with weights 1 through 9 in base b. Thus C(X)=A(X)C(Xᵇ), A(0)=c(0)=1 and deg A≤45(b−1). The result below also applies to any scalar Mahler equation with this degree bound and c(n)²=p(n), where p is the exact period-T nine-part partition parity, T=10080. Set c(n)=0 for n<0. Its parity has a run p(T−44)=⋯=p(T−1)=0. The divisor and trailing-zero checks in floor-lift.js, together with the Fourier support of full order T in automatic-fourier-rank.md, establish these facts exactly.

Choose m=bᵉ≥T and write g=gcd(m,T), d=T/g. Iteration gives C(X)=Aₑ(X)C(Xᵐ), with deg Aₑ≤45(m−1). Put a_i=[Xⁱ]Aₑ. For 0≤j<m, a_j=c(j), and
     
    c(mn+j)=∑_{s=0}^{44} a_{j+ms} c(n−s).

The carry bound is uniform in e. If p(n)=1 and d∤n, translation by mn is not a period of p, because T is its least period. The translated and original supports have equal cardinality modulo T. Thus some 0≤j<T has p(j)=1 and p(mn+j)=0. Select the least such j for the residue of n. Since a_j=c(j)=±1, the forced zero gives the integer linear identity

    c(n)=−a_j ∑_{s=1}^{44} a_{j+ms} c(n−s).

All these recurrence coefficients depend only on n mod T. If p(n)=0 then c(n)=0 directly. Leave unconstrained only the phases R={0≤r<T : d|r and p(r)=1}. For each T-block write S(q)=(c(qT+r))_{r∈R}; every entry belongs to {−1,1}. The 44 terms immediately before each block vanish; at the initial block negative indices also vanish. Induction in r produces integer rows P_r, independent of q, such that

    c(qT+r)=P_r S(q)    (q≥0, 0≤r<T).

Use P_r=0 at zero-support residues, a coordinate row at exceptional residues, and the displayed deterministic recurrence elsewhere. Consequently the matrix (c(qT+r)) indexed by block q and phase r has rank at most |R|. There are at most 2^|R| distinct T-blocks. The theorem bounds their possible shapes; it does not assert that the exceptional signs are freely assignable.

For g=32, d=315 and R={0,315,2520,2835,3780,4095,4410,5985,6930,8505,8820,9135}. Thus 12 signs determine all 4860 nonzero coefficients of each block, by the same integer matrix in every block. For g=1,2 there is only phase zero, and every block must be its initial sign times the first block. For g=4,6,8,9,16 one obtains 2,3,4,4,6 exceptional phases, respectively.

**Block transitions.** Write the original one-level mask as A=∑a'_i Xⁱ. For each digit j and each exceptional r, divide Tj+r=b t+z, 0≤z<b. The one-level carry identity gives

    S(bq+j)_r = ∑_{s=0}^{44} a'_{z+bs} P_{t−s} S(q),

where phases t−s<0 contribute zero by the gap. This constructs integer matrices M_j with S(bq+j)=M_jS(q). In the g=32 case their reachable amplitude set has at most 4096 elements in any flat solution.

For a positive certificate one may supply the initial amplitude vector with c(0)=1, verify closure of its finite reachable orbit under these M_j, verify the expected flat phase outputs P_rS and verify **all** one-level scalar coefficient recurrences for the proposed values P_rS. The scalar power-series equation and constant term uniquely determine all coefficients, so these finite conditions suffice for the full signing. Verifying the recurrence only at exceptional phases supplies necessary conditions.
