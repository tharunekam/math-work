# Weighted mixed-sign dominance with a real-domain dyadic certificate (G26)

Continuation of raw_mixed_budget.md and deficit_debit.md. Do not attribute historical W103 rounded cuts or other prior work to this milestone. The graph transfer remains mathematical; the root prize theorem is open.

## New statement

Under the same actual C4-free graph assumptions at every fixed Ramsey offset j, let E be limiting clipped excess energy, b limiting fraction of nonprincipal roots in mixed-sign irreducible characteristic factors, and s limiting fraction in one-sign nonlinear irreducible factors. Both are counted with characteristic multiplicities and normalized by the whole graph order.

For arbitrary degree residues and arbitrary factor degrees the new conclusions are:
  E<=.225 => b >= .004+s/2;
  E<=.223 => b >= .030+s/2;
  E<=.220 => b >= .065+s/2.
Equivalently, if I=b+s is the nonintegral fraction, b>=I/3+2k/3 for k=.004,.030,.065, respectively. The previous uniform absolute bound .070 at E<=.220 is retained independently (take the maximum). The positive lower bounds on b are not existence assertions about spectra or graphs.

## Retain the one-sign nonlinear raw cost

Take a convergent subsequence as in raw_mixed_budget.md. Write r=dist(sqrt(d),Z) in the limit, u=4r^2, v=4(1-r)^2, c=r(1-r), and n,i,s,b for the disjoint fractions of nearest integer, other integer, one-sign nonlinear, and mixed-sign roots; n+i+s+b=1. The two-integer norm gives raw energy of one-sign nonlinear roots at least (4-4c)s, so in contrast to the prior raw test do not replace this by v*s. Since 4-4c-v=4r, the stronger exact necessary inequalities are
  tau >= u*n+v*(1-n-b)+4r*s,
  (3-4c)*s <= E.
The second follows even without the new full deficit debit, by replacing f with 1+(f-1)_+. The latter debit only strengthens it. All errors from principal removal and scale correction vanish as previously proved; no assumption on degree or multiplicity of the irreducible factors is required.

Retain the three clipped constraints (1-u)n<=1-tau+E, un<=tau-E, u(1-u)n<=e, with e>=0, n>=0, n<=1, s>=0, 1-n-b>=0 and the established coupled budget
  (9/20)(tau-943/1350)^2+(41209/390625)e <= E-2591/12500.
Write L=2591/12500, M=41209/390625. For E<=.225 this implies L<=E, and the prior graph result gives tau>=1/2 and the budget implies tau<1. All these are actual graph necessary constraints.

## Polynomial cell test with no division

For a contrary profile b<=k+w*s with w=1/2, take a closed rectangle [r0,r1] x [lo,hi] within [0,1/2] x [1/2,1] and E<=Emax. Put
  u0=4r0^2, u1=4r1^2, v0=4(1-r1)^2,
  d0=min(u0(1-u0),u1(1-u1)),
  dist=max(0,lo-tau0,tau0-hi), tau0=943/1350,
  budget=Emax-L-(9/20)dist^2,
  D=3-4r1(1-r1), C=max(0,v0*w-4r0),
  B=(v0*(1-k)-hi)*D-C*Emax, A=(v0-u0)*D.
Then D>=2, A>=0, C>=0. The raw energy inequality implies
  tau >= v0*(1-k)-(v0-u0)*n-C*s,
and the one-sign cost implies D*s<=Emax. Multiply by D and eliminate s using C>=0; because tau<=hi, B<=A*n. The remaining constraints imply
  M*e<=budget,
  (1-u1)*n<=1-lo+Emax,
  d0*n<=e,
  u0*n<=hi-L.
Consequently any one of these strictly positive margins excludes the entire closed rectangle:
  -budget;
  B-A;
  (1-u1)*B-A*(1-lo+Emax) when u1<1;
  M*d0*B-A*budget when d0>0;
  u0*B-A*(hi-L) when u0>0.
Every margin is a polynomial/rational expression with min/max but no cap division. This also handles zero denominators and closed boundaries without a special approximate step.

The recursion tests a cell and, if needed, splits both coordinates at their rational midpoints. The four closed child rectangles cover the parent. Exact Python Fraction replays verified three full-domain covers: at .225 (fuel 11) 688 excluded leaves; at .223 (fuel 10) 583 leaves; at .220 (fuel 9) 316 leaves. Total 1,587 leaves and 2,115 visited cells. Every tested nonnegative-budget cell also verifies equivalence of this cross-multiplied criterion with the divided-cap criterion. Both replays byte-identical.

The Lean source RelativeMixed.lean closes the real-domain step for these new weighted certificates: generic real cell exclusion, rational-to-real cell transfer, induction on recursive cover and the three exact real-domain exclusion statements, in addition to the three closed rational cover certificates. All nine declarations passed the strict pinned kernel in run 49205440079, job 151372538911, after repairing decidability inference and rational-to-real casts without changing statements (failed run 49204950096). The three real-domain exclusions now follow entirely from the scalar hypotheses in Lean. Receipt: verification/g26/relative-mixed-receipt.json. These scalar results do not themselves formalize the graph-to-profile derivation or solve the root.

Audit source SHA256 05931eb61513794ab79b9b90f759cadd228a048951ec842013047ec26c3e95a2; output SHA256 5f311bd04037dac728bf4167d1fdb9812b9959844d4f024860fe695555e3d4ee.
