# Comparing the current wheel against Hughes's stage-one frontier

Scott D. Hughes published a 41-class open set for N modulo 46,189, with n=2520N. His [stage-one partition](https://github.com/scottdhughes/erdos647-proof-chain/blob/be657cf1b89aebb98bbb8117f29c0456a8435ac6/lean/Erdos647ResiduePartitionStage1.lean) subtracts 55 closed classes from 96 initial survivors. We reconstructed these named finite sets from the author's sources at the pinned commit. The crosswalk uses no conjectural open-set axiom, and imports no external Lean declarations.

Let W=360360, Q=17·19·W=116396280. The necessary base wheel gives n=Wt, hence N=143t. Test every residue t mod 323 using the bound 2τ(gcd(n−k,Q)). Since τ(Q)=768, only positive k<1534 can violate k+2 by this bound. For a true positive representative large enough that Q²<n−1533, every violation gives a genuine paired-divisor obstruction (the complementary divisors are distinct). The calculation enumerates residue classes only and does not assert the existence of a witness in any class.

Exactly 41 mapped residues survive, **the same set** as Hughes's 41 classes. The six single-prime options for n mod17 and eight for n mod19 leave 48 pairs. Each of the seven further exclusions comes from the joint divisibility in one shift:

| n mod 17 | n mod 19 | shift k | forced divisor d | 2τ(d) | k+2 |
|---:|---:|---:|---:|---:|---:|
|11|7|45|14535|48|47|
|11|11|11|3553|16|13|
|13|11|30|9690|64|32|
|13|13|13|4199|16|15|
|14|14|14|4522|32|16|
|15|15|15|4845|32|17|
|16|16|16|2584|32|18|

For every remaining class, *all* k pass the numerical test using this one Q. For any divisor d of Q dividing n−k, τ(d)≤τ(gcd(n−k,Q)), so choosing a different single divisor from this same modulus cannot produce a stronger lower bound of this form. The test neither reduces the known 41 classes nor decides whether any contains a witness. This is an independently reproducible elementary crosswalk, not a new Lean proof of Hughes's results.
