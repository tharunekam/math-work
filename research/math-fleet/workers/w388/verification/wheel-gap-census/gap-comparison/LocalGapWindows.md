# Actual gap lengths in short windows at subquadratic heights

Write \(L=\log x\) and \(u=\lfloor x/2\rfloor\). Let an assignment of one class for each prime up to \(u\) cover \([1,H]\), where \(x\le H\le x^{2-\epsilon}\) for fixed \(0<\epsilon<1\). Put \(w=(H/x)L^6\). For fixed \(\eta>0\), every \([d,d+V]\subset[1,H]\) with \(V\ge w^{2+\eta}\) contains at least \(c_{\eta,\epsilon}V\) distinct elements of the actual primorial gap set at cutoff \(x\), for all sufficiently large \(x\).

Take \(\ell=\lfloor V/8\rfloor\), the left arm \([1,\ell]\) and the right arm \([d+2\ell+1,d+3\ell]\). Every right-minus-left difference lies in the prescribed window. Let \(U\) be the positions missed by the original rows at primes \(p\le w\). In each arm the lower linear sieve gives \(\gg_\eta \ell/\log w\) points of \(U\). Indeed \(\log\ell/\log w\ge2+\eta/2\) eventually, the squarefree intersection errors are at most one, and a fixed-power level below \(\ell\) retains a positive margin above two.

Charge to each retained point the sum of the sizes of original later rows that contain it, using the upper bounds \(H/p+1\). On either arm the total is at most
\[
 \sum_{w<p\le u}(\ell/p+1)(H/p+1)
 \ll \ell H/w+(\ell+H)\log\log x+x.
\]
At least half of the surviving points on each arm are within twice their own arm's mean. That mean is \(o(x/L)\). The first term after division is \(O(x\log w/L^6)\). For the two short-arm errors use \(H=xw/L^6\), \(\ell\gg w^{2+\eta/2}\), and \(w\ge L^6\). Call the two cheap subfamilies \(A,B\).

For each \(a\in A,b\in B\) erase the old rows that hit either point, change those rows to avoid both, and repair the \(o(x/L)\) newly exposed sites other than the two marks. The prime number theorem supplies \(\asymp x/L\) primes between \(u\) and \(x\). Each nonzero difference between a repair site and either mark, being at most \(H=o(u^2)\), rules out at most one prime in this band. Assign a different available prime to each repair; assign the others classes avoiding both. All primes at most \(w\), including two, already avoid the marks. The resulting interval has precisely those holes. CRT gives a consecutive periodic unit gap, which occurs in the canonical finite gap set. Its only possible seam value is 2, and 2 occurs internally for \(x\ge5\), as detailed in Comparison.md.

For a fixed even difference \(h\), the two-point upper sieve on the left arm bounds its multiplicity by
\[
       \ll \ell S(h)/\log^2 w,\qquad
 S(h)=\prod_{\substack{p\mid h\\p>2}}(1+1/(p-2)).
\]
Use primes through \(\min(w,\ell^{1/10})\), comparable logarithms and level at most \(\ell^{1/2}\). At each squarefree modulus \(e\) the unsmoothed counting error is at most \(2^{\omega(e)}\); logarithmic coefficient factors cost only powers of \(\log\ell\). For any shifted window of width \(V\) contained in \([1,H]\),
\[
 \sum_{d\le h\le d+V}S(h)^2\ll V+(\log(3H))^4.
\]
For this estimate expand into positive squarefree divisor weights. The prime weight \((1+1/(p-2))^2-1\) is at most \(4/p\) for \(p\ge5\); the prime three contributes a fixed factor. Each \(e\)-progression contributes at most \(V/e+1\). The weighted main product converges, and the rounding terms have total \(O(\log^4(3H))\). Since \(V\ge L^{12}\), this is \(O(V)\). Summing pair multiplicities over the set \(\Delta\) of occurring differences and applying Cauchy gives \(\ell^2/\log^2w\ll \ell\sqrt{V|\Delta|}/\log^2w\). With \(\ell\asymp V\) this proves \(|\Delta|\gg V\).

The whole-height, full-density subquadratic comparison, prior rich-set construction, and literature references are in DistinctLengths.md. The estimates here apply separately to each requested window. Its witnesses may use different full residue assignments. Every realized gap belongs to the same fixed primorial gap set. This derivation has received an independent mathematical review. The analytic sieves and the full statement have paper proofs.
