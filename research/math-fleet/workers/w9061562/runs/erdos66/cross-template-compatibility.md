# Why uniform single-template bounds do not glue adjacent scales

A finite exact counterexample isolates the missing hypothesis. Let D⊂Z/mZ be an asymptotically flat template with ordered self-convolution r_D(g)=(1+o(1))F uniformly, with F→∞ and F=o(m). Both D and E=−D separately satisfy that estimate, since r_E(g)=r_D(−g). Their mixed count at zero is nevertheless

    r_{D,E}(0)=|D|=(1+o(1))sqrt(mF).

The last equality follows by averaging r_D. Its ratio to F tends to infinity. The issue already occurs with identical periods, colors of identical density, and estimates that hold at every self target. On adjacent length-m integer blocks choose representatives from D and from −D. If all complements are taken in [0,m), the pairs d≠0 and (−d mod m) have representative sum m; they all strike the same ordinary target after applying the block offsets. Thus self-uniformity alone cannot justify either power windows or a global limit.

For templates D_P⊂Z/PZ and D_Q⊂Z/QZ of coprime periods, let E⊂Z/(PQ) correspond to D_P×(−D_Q) by the Chinese remainder theorem, and let s_n be the residue satisfying s_n=0 (mod P), s_n=n (mod Q). The exact identity

    1_{D_P}(x) 1_{D_Q}(n−x) = 1_E(x−s_n)

holds on the integers. Over a full period the sum is exactly |D_P||D_Q|. Over a bounded part of an ordinary sum one instead counts E in the translated interval. In particular, for comparable shell sizes X and P,Q of order X divided by slowly growing factors, the interval available has length at most O(X), whereas the joint period is PQ of order X² up to slowly varying factors. A uniform relative estimate on the long complete period gives no estimate at the required shorter scale. On a length-X interval the expected count is of order log X for critical densities.

A precise sufficient short-interval criterion for macroscopic mixed contributions is as follows. Subdivide each comparable shell into cells of relative length at most 1/b(X), where b(X)→∞ very slowly, take the density to be its midpoint value, and retain cells in [δn,(1−δ)n] for fixed δ>0. At a given target n∈[X,2X], the partition intersections with their reflected partners form O_δ(b(X)) intervals where both templates are fixed. Uniform bounds of o_δ(log X/b(X)) for the absolute discrepancy of each such translated interval from its CRT density give total error o_δ(log X). The same argument for shared periods uses the corresponding mixed period law. Passing to the full representation would also require a bound O(sqrt(δ) log X)+o_δ(log X) on the omitted endpoint contributions, followed by δ↓0. The continuous density a sqrt(log x/x) then integrates to πa² log n. The reflection example demonstrates that these joint estimates are substantive independent requirements.

The tagged construction verifies mixed estimates when stages use a common prime field construction and their nested widths stay appreciably larger than 1. The proved subpower construction avoids transitions inside its chosen windows. At present neither argument supplies the requisite mixed discrepancies uniformly through an unbounded succession of comparable prime changes.
