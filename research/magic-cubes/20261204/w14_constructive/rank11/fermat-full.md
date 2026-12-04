# The complete companion Fermat group and positive rows outside the old image

Let d=13293998056584952174157235, E⁺:Y²=X³+16d² and E⁻:y²=x³−432d². Their rational cyclic 3-isogenies compose to multiplication by three. The full rational group on E⁺ is given in saturation.md. Its cubic-descent kernel K is the rational image of E⁻ under the dual isogeny. The rational kernel of the latter is trivial: its two geometric nonidentity points have abscissa zero and negative ordinate square −432d².

There is an explicit inverse. At Q=(X,Y) in K set r³=Y+4d and s³=Y−4d, using the unique rational cube roots. Then rs=X, and the unique preimage in E⁻ is

    x=24d/(r−s),       y=36d(r+s)/(r−s).

The direct isogeny back is ((x+4b/x²)/9, y(1−8b/x³)/27) with b=−432d². The script checks every equation and every image exactly. Applying this inverse to a full integral basis of K therefore gives the full rank-eleven rational group of E⁻. Its torsion is trivial, since K contains only the identity torsion element of E⁺. The eleven exact preimages are in fermat_basis.tsv. They are expressed in a reduced basis for subsequent enumeration by a unimodular 11×11 matrix in fermat_reduction.log.

The old ordinary directions in algebra/highrank_four.py were the forward images of the eleven published E⁺ points. Their dual images are 3 times the published generators on E⁺. Accordingly the old group has index [K:3E⁺(Q)]=81 in the newly explicit E⁻(Q). Membership of any new vector in that old group is checked by divisibility of every free coordinate by three and vanishing of its torsion coordinate after mapping to E⁺.

For a Fermat point with y>36d its positive lower and upper cube roots are u=(y−36d)/(6x), v=(y+36d)/(6x). At rounded native height at most 100, using the reproducible integer form in fermat_reduction.log, there are 56,934 nonidentity signed points. Exactly 19,028 give positive pairs. Of those, 18,794 lie in the 80 new cosets. The script checks v³−u³=d for every pair and checks that all the lower roots are distinct. The three shortest positive pairs outside the old group, ordered by the largest numerator or denominator of their two reduced fractions, are

| Lower root u | Upper root v |
|---:|---:|
| 529619106983/5619 | 1358481403778/5619 |
| 21326400588223/545067 | 129316082385538/545067 |
| 667830158546249/2287629 | 770263829471954/2287629 |

Their primitive integer 3×2 array is

    24458812245706191703947   62737241077965899476602
    10153094395685001709899   61564931499298387589994
    75754979451784323644251   87374491593972536541046

It has six distinct positive entries, with a common cube difference across its three rows. This gives two columns.

To reproduce, run fermat_basis.py first, run PARI on fermat_reduction.gp, then run fermat_vectors.py 100 /dev/shm/fermat.vec prepare. Redirect PARI's output on fermat_vectors.gp to /dev/shm/fermat.vec and run fermat_vectors.py 100 /dev/shm/fermat.vec run. This regenerates both the exhibited rows and the larger transient /dev/shm/fermat.points file used by the two searches below.

## Two numerical extensions

For two column gaps d,t³d a direct grid requires three lower roots u_i, each of which equals t times another lower root u'_i. The full rows would then be (u_i,v_i,tv'_i). Reversing the pairs handles 0<t<1. Among the 181,022,878 quotients greater than one from the 19,028 positive rows, no two are equal. The modulus-256 discrete-log partition at 1000193 includes every quotient exactly once; all roots are units there and at the two further primes 1000000007 and 1000000009. Every collision on both further primes is passed to exact rational comparison. Compile fermat_ratios.cpp with C++20, GMP and GMPXX and give it the regenerated .points file.

For arbitrary third-column gap, take the first 80 of the ordered positive rows. For each unordered pair i,j set g=u_j³−u_i³ and form two rationals on E⁻_g from (u_j,u_i) and (v_j,v_i). For any a³−b³=g the exact Fermat point is (12(a²+ab+b²),36(a+b)(a²+ab+b²)). For coefficient pairs |m|,|n|≤4 use the corresponding point mP+nQ to give a new pair of roots w_i,w_j, then test each remaining row k for the single missing cube u_k³+w_i³−u_i³. The identity and the two original positive vectors are omitted. Forty-seven good primes are used; if g or a known coordinate degenerates locally, the prime imposes no restriction for that core or proposed shift. A row with a nonintegral residue is always retained at its prime. A transverse point at projective infinity or x=0 is also retained. An actually nonoriginal shift is detected at any prime where the finite shift differs from 0 and d. Inconclusive combinations are sent to the exact verifier.

The run produced 246,480 transverse choices distinguished from the original columns, and tested 4,689,528,480 remaining corners. Every candidate was eliminated by the finite-field tests. The computation uses precisely the 19,028 enumerated positive rows for the third row; it gives no bound outside the specified lattices. Compile incident.cpp with C++20, GMP and GMPXX and run it on the .points file with arguments 80 4. The published incident80_4.out is empty; incident_verify.py reconstructs and tests all output candidates against the exact nine-root verifier.
