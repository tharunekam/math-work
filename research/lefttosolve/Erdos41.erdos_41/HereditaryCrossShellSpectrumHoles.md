# Common holes in all earlier four-sum spectra at the mean-spacing scale

Let A be any finite or infinite ordinary B₃ subset of the nonnegative integers. For a physical scale T≥1 put F_T=A∩[0,T] and Y_T=A∩(T,2T]. If W⊂Y_T, write D(W) for its positive site differences. Fix c,δ,K>0. Call T bad at cutoff η if some W with |W|≥δ T^(1/3) and some real H with cT^(2/3)≤H≤ηT satisfy

    |D(W)∩[1,H]| ≤ K H/T^(1/3).

Then, allowing A to vary between different moving windows,

    lim_{η↓0} limsup_{L→∞} sup_{A,X≥1} (1/L) ∫_[X,X exp L] 1_bad(T) dT/T = 0.

The supremum takes all the rows A and all starting positions X≥1 independently. No cubic cap or lower density is assumed. Every positive difference counted here lies outside the *entire* old spectrum 2F_T−2F_T. Indeed if y−y'=a+b−c−d then y+c+d=y'+a+b, contrary to B₃ since the two nonold sites are distinct. This misses every four-term comparison from every older shell simultaneously. B₃ also implies ordinary Sidon uniqueness of each positive difference, so ordered close pairs count distinct integer holes, including across any collection of disjoint groups of vertices.

At H=cT^(2/3) and on a terminal shell with ≥δ T^(1/3) sites, this forces arbitrarily large multiples of T^(1/3) common holes. The width H and retained sites can depend on the entire row. The upper frequency concerns long moving logarithmic intervals, not every isolated physical scale.

## A compact argument at changing physical resolutions

Write μ_T=T^(−1/3)Σ_{a∈A}δ_{a/T}. Integer triple packing bounds the mass in every compact physical interval uniformly, including for changing rows. The full logarithmic-window laws have subsequential vague limits invariant under the normalized dilation μ(E)↦b^(−1/3)μ(bE), for each fixed b>1. Each limiting μ is atomless and satisfies the signed capacity μ³{x+y−z∈J}≤2|J| for bounded real intervals J. These facts follow by discarding O(T^(2/3)) cancelled triples per compact window and applying integer B₃ to the other signed labels. In particular the compactness and signed capacity are independent of any lower growth assumption.

For clarity, the singularity proof of `StationaryTangents.md` also applies here, including an atom of the law at the zero measure. A nonzero sample has inf supp μ=0 almost surely: otherwise the logarithm of that finite positive infimum would have a finite translation-invariant distribution under one nonzero step, impossible by partition into intervals of that step size. Thus every [0,ε] has positive mass in every nonzero sample almost surely. The original disjoint-shell estimate (2) in that note and its annealed critical 1/|x+y−z| integral use only capacity and invariance. If μ dominated a nonzero bounded density on a compact shell, its density autocorrelation would be continuous and positive near zero; using positive μ mass in [0,ε] makes the annealed critical cross-energy infinite exactly as in that note. Hence every nonzero sample is singular. This proof applies to the varying finite-row laws just described.

Suppose a contradiction has bad frequency bounded below along η_i↓0 and L_i→∞. Restrict the laws to their bad scales, with the same normalization (finite subprobabilities). Their limiting μ-marginal is dominated by the full stationary limit law. T→∞ in probability uniformly on all windows because the portion below any fixed cutoff has logarithmic length O(1). On a bad sample select witnesses H,W. Such witnesses can be chosen measurably: membership of F_T,Y_T and each finite W is piecewise constant, and for fixed W the difference count changes only at its finitely many positive difference values, giving an elementary finite enumeration of the admissible intervals of H. Let ν=T^(−1/3)Σ_W δ_{a/T}. Joint compactness gives a limiting submeasure ν≤μ of mass ≥δ supported on [1,2]. The domination follows on nonnegative continuous tests; finite support in [1,2] preserves mass under weak convergence.

For r>0 let E_r(ν)=r^−1∬(1−|x−y|/r)_+ dν(x)dν(y). It is the squared L² norm of ν convolved with the uniform probability density on [0,r]. Thus E_{2r}≤E_r: the larger box is obtained by convolving the smaller with half masses at 0 and r. Each fixed E_r is continuous on weakly convergent measures on [1,2].

Put h=H/T and choose a dyadic r∈(h/2,h]. The exact finite row gives

    E_r(ν) ≤ [|W|+2|D(W)∩[1,H]|]/[r T^(2/3)] ≤ 2C/c+4K,

using |W|≤C T^(1/3), hT^(1/3)≥c, and the bad-sample inequality. All fixed coarser dyadic energies enjoy the same bound since r≤η_i→0. It passes to every dyadic energy of the limit. The box convolutions are therefore bounded in L² even as the kernel tends to a point mass. A weak L² subsequence and testing against continuous compactly supported functions show ν has an L² density. Its positive mass and ν≤μ contradict almost-sure singularity on this bad sublaw. This proves the asserted frequency statement, including the simultaneous choice of H down to the specified mean-spacing scale.

## Disjoint cliques in the common hole set

Fix c>0 and an integer k. On a log-typical scale, uniformly over W⊂Y_T, all but o(T^(1/3)) of its vertices may be partitioned into disjoint k-tuples of diameter ≤cT^(2/3). Here o(T^(1/3)) means that for every fixed error fraction the failure frequency tends to zero as the moving window's length tends to infinity. All k-choose-two positive differences within the selected tuples are distinct *between* tuples as well, and are holes for every older four-sum spectrum.

To prove it, bin [T,2T] by intervals of width H=cT^(2/3). Select all W-vertices in bins of W-occupancy ≤M, where M is a fixed threshold. Each selected vertex has at most 3M neighbors at distance ≤H (use half-open bins), so these selected sites give O(M T^(1/3)) distinct close differences. If there were a fixed positive fraction of T^(1/3) such sites it would contradict the main result with correspondingly large K. Uniformly outside a set of log-frequency tending to zero, discard these sparse bins. In the remaining bins form k-tuples arbitrarily, leaving at most (k−1)/M of the retained mass unused. Choose M sufficiently large for the prescribed error, using the uniform upper bound on |Y_T|. This proves the assertion. It also supplies arbitrarily many edge-disjoint matchings of near-full size by increasing k.

A true cubically dense candidate must therefore reserve many structured common holes at every log-typical rich scale, not just one isolated missing integer in a quartic spectrum. No argument here excludes rows capable of reserving those holes.
