# Independent review: raw-cubic Laplace cells

**PASS, with no correction required.** This review binds report SHA256 `ed796e18e6ec71436367846eef1f1e0ee08b716e80a8737e4cbd8d222a085da0` and manifest `2558950e8f0018cef8f8f45ed5750873b0aae7b69a01052c3b87be963cbb7bfa`.

Reviewer: **github_triage**, independent noncontributor to the theorem and obstruction. The author's sources and all frozen input identities were checked without alteration. This is ordinary mathematical review with fixed exact arithmetic, not native verification.

## Scope of the accepted results

| Statement | Verified scope |
|---|---|
| One-prime positivity | Complete centered cells for a positive Laplace-mixture kernel; the nearest-multiple boundary argument also handles the complete one-prime composition sum |
| Infinite negative family | The specified weights of primes 3 and 7 only, for every integer \(t\ge1\) |
| Degree 66 negative witness | Exactly the nine declared compositions, with every active cutoff prime retained |
| Simultaneous CRT positivity | All explicit centering, integer-indexing, positive-domain, active-prime and integrability hypotheses |
| Full-cutoff boundary obstruction | The literal all-odd-primes-through-\(n\) modulus, for \(n\ge5\) |

## One-prime argument

The only negative local moment is incidence three, which requires \(p\mid n\). The cell counts are correct: \((p-1)(p-2)\) zero-incidence points, \(3(p-1)\) one-incidence noncentral points, and one negative center. Their uniform sum is \(p^2/(p+1)>0\).

All noncentral weights are positive and reflection-symmetric. Pairing opposite offsets in each exponential kernel produces cosh factors at least one, proving the stated central-kernel lower bound. The positivity of every point follows from positive multiple centers and the offset bounds.

For odd \(p\), nearest-multiple representatives are unique. A positive composition with three \(p\)-divisible parts is a valid center and belongs to a full cell. Consequently a cut boundary piece contains no negative local weight. The reciprocal kernel and the stated inverse-power kernels satisfy the positive-measure representation. Any derivative kernel must satisfy the same finite-value condition after multiplying its measure.

## Obstruction and fixed actual witness

The two-prime class table is exact: negative center \(-215/32\), positive total \(21/8\), and uniform sum \(-131/32\). The added seven-factor is positive and reflection-symmetric. For every \(t\ge1\), the reciprocal-to-central ratio is bounded by
\[
(21/20)^2(24/22),
\]
leaving strict gap \(15671/4400\). Thus the infinite two-prime family is negative as stated; no full-cutoff claim is substituted for that family.

At \(t=1\), complete prime factorizations of the parts 20 through 26 give exactly the active odd primes \(3,5,7,11,13,23\). Independent grouped arithmetic for the nine prescribed compositions reproduced
\[
-\frac{93557683543}{11232277056000}.
\]
The separately reconstructed two-prime reciprocal sum is
\[
-\frac{6495934777}{16848415584000}.
\]
These two quantities are correctly distinguished. Prime-two completion multiplies the actual degree 66 cell by \(1/3\), and the cubic first-row weight is another positive factor \(1/24\). First index one excludes additional common-divisor dilations.

## Simultaneous CRT theorem and its boundary

The CRT construction uses actual integer representatives, not an ambiguous residue-class sum. The first two coordinates recover every \(u_p,v_p\) modulo \(p\), so its \(M^2\) points are distinct. For each \(p\mid n\), the required divisibility of all center coordinates makes the one-prime reflection argument apply. For \(p\nmid n\), every local moment is positive. The finite tensor-product sum factors inside the Laplace integral into positive local factors.

Every cell point is assumed positive and has finite kernel value; hence the finite signed sum is integrable. Strict positivity uses a nonzero positive measure. A complete-cutoff application must retain every prime active anywhere in that cell. The proof correctly refuses to absorb omitted periodic prime weights into an assumed Laplace kernel.

For the literal full cutoff and \(n\ge5\), the proof that \(M>n+2\) is valid: otherwise any odd prime divisor of \(M-2>1\) would divide both \(M\) and \(M-2\). A complete CRT cell would then require \(M\) distinct first-coordinate residues inside only \(n-2\) positive coordinate values, which is impossible.

## Review limits

The compact independent check imports no author code, evaluates only the declared nine-point witness and its closed constants, and performs no coefficient range or native job. The symbolic infinite-family and CRT conclusions were reviewed as proofs rather than inferred from that calculation.

The accepted result is a boundary for this cell strategy. It does not prove a negative complete raw moment, first-row coefficient or catalogue coefficient. Adaptive smaller-modulus cells and compensation across boundary pieces remain unproved possibilities.
