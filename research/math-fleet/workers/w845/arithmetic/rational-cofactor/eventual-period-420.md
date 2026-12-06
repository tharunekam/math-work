# A lower bound for the largest eventual period

At least one raw row of an eventually periodic flat signing of Newman's nine-factor product must have least eventual period greater than **420**. This allows independent periods, arbitrary sign phases and arbitrarily long preperiods. It also applies to a rational generating function in each of the nine rows, since a rational recurrence with a finite output alphabet has finitely many consecutive states and is eventually periodic.

The proof uses the binary equation and odd translation average from eventual-row-periods.md. If all original periods were at most 420, the projected periodic bit row at weight k would have a period d≤420 with odd(k)·odd(d) dividing 315. Its projected residue-zero sign can be freely chosen, and there are 45 arbitrary binary homogeneous columns X^j P to account for initial conditions. On even-parity sites the correction Y must equal U(n)/2 modulo two, for the ordinary integer partition series U and its binary reduction P.

For the first row, each eligible d divides at least one member of the divisibility-maximal list 224, 240, 252, 256, 280, 288, 315, 320, 336, 360, 384, 420. A row with period dividing e is also e-periodic, so the twelve cases cover every first row in question. For each case take the 0/1 residue-column space for that first-row period, and enlarge the other eight row spaces to the sums over all their eligible periods. An individual zero-sum certificate rules out each of these twelve enlarged spaces.

The certificate documents the set of degrees witnessing each contradiction. For those degrees all ordinary counts are even, the XOR of their halves is one, and the XOR of every allowed homogeneous or residue column is zero. Thus no completion at unexamined sites can repair a violation. The largest tested certificate degree is 14726. Degree here refers to a window in the periodic tails after shifting beyond every preperiod, and does not assert a bound on the first failure from the original index zero.

To generate the certificates, call solve(420,18060) from eventual-period-branches.js. To replay them independently, run

```sh
node -e 'const c=require("./eventual-period-420-certificates.json"); console.log(require("./verify-period-branches").verify(c))'
```

The replay rebuilds ordinary integer partition counts and the eight-factor counts with each individual weight omitted. It uses residue buckets, checks coverage of every eligible first-row period and inspects every eligible period at the other eight weights separately. It has no dependency on the binary linear-system generator. The complete infinite question also permits longer periods and nonperiodic inputs.
