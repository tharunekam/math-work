# Order-four characters and parity in perfect signed B3 packings

Worker w34, Erdos 241. Let A be a B3 set in a finite abelian group G and S=A+A-A, with repeated labels allowed. Write m=|A| and M=|G|. The following finite claims concern S=G. They complement the earlier odd-group and cyclic asymptotic results.

## An order-four character rules out odd cardinality

For a character chi put F(chi)=sum_{a in A}chi(a), Q=|F|^2. Full signed support forces M=m(m^2-m+2)/2, and on every nonprincipal character

    F(2chi) conjugate(F(chi)) = (2m-2-Q(chi))F(chi).                  (1)

Both equalities follow from the exact signed-fiber identity already checked in W34SignedTransform.

Suppose m is odd and chi has exact order four. Its values are 1,i,-1,-i. Write F(chi)=u+iv and F(2chi)=k, where u,v,k are integers. Modulo two, m is congruent both to u+v and to k. Thus k!=0 and at least one of u,v is nonzero. At the order-two character 2chi, equation (1) gives k^2=m-2. At chi its real and imaginary parts give

    (u^2+v^2-(2m-2)+k)u=0,     (u^2+v^2-(2m-2)-k)v=0.

Both coordinates cannot be nonzero, since their factors would force 2k=0. The square of the single nonzero coordinate is 2k^2+2+k or 2k^2+2-k. In either case there are integers X=4k+1 or 4k-1 and Y with X^2-8Y^2=-15. Reducing modulo 3 forces both X,Y divisible by 3, which contradicts the same equation modulo 9. This proves that every odd-cardinality B3 set in a group admitting an order-four character has a missing signed value.

Consequently the 2-Sylow subgroup of any even-order G with a perfect odd-size A must be elementary abelian, by the structure theorem and character duality. At a nontrivial order-two character the same parity argument gives m=k^2+2 with k odd. In particular m=3 modulo 8, so 4 divides M=m(m^2-m+2)/2. An even cyclic ambient group then has an order-four character and is excluded. Together with W34OddGroupGap, this excludes perfect signed support in **every cyclic group for every odd m>=3**, with no size threshold. The Lean candidates W34OrderFourArithmetic, W34OrderFourCounts and W34OrderFourGap implement the order-four obstruction.

The elementary 2-Sylow case can occur. In (Z/2)^2 times Z/3 take A={(0,0,0),(1,0,1),(0,1,2)}. The ten unordered triple sums are distinct. Indeed, writing j,k for the multiplicities of the last two labels, the first coordinates record their parities. Among pairs j+k<=3 with fixed parities the possible changes from their minimum pair are (0,0),(2,0),(0,2), whose third-coordinate residues are distinct. The signed-support count gives 12 elements, equal to the group order.

## The parity quotient has one exceptional residue

Assume S=G, m is odd and M is even. Put V=G/2G, v=|V|. By the preceding obstruction v is the full 2-part of M. Write N_r for the number of labels in each quotient residue. Every nonprincipal character of V has values +/-1; its N-transform is +/-k for the same k=sqrt(m-2)>0. Fourier inversion shows that for any r,s, v(N_r-N_s) is k times an integer of absolute value at most 2(v-1). Since k is odd and v is a power of two, k divides N_r-N_s. The same bound gives |N_r-N_s|<2k. The counts take exactly two values differing by k, as a constant vector would have zero nonprincipal transforms.

Write N_r=a+k 1_P(r) for a nonempty proper subset P of V. All nonprincipal transforms of 1_P are +/-1. Finite Parseval then gives |P|v=|P|^2+v-1, so |P|=1 or v-1. Thus there is a single exceptional residue, whose count differs by +k or -k from the common background count. In the +k case v divides m-k. In the -k case v divides m+k and nonnegativity of the exceptional count gives

    v <= (m+k)/k = k+1+2/k.                                          (2)

Here v>=4 since m is 3 modulo 8. The integers m-k and m+k differ by 2k of 2-adic order one, so the two residue cases cannot both occur.

This excludes infinitely many further odd cardinalities in all finite abelian groups, even among k^2+2 with k odd. For every s>=3 let k_s be the least positive odd root of k^2+k+2=0 modulo 2^s. There is exactly one odd root modulo 2 and it lifts uniquely at each stage: replacing k by k+2^s changes the polynomial by exactly 2^s modulo 2^(s+1), since its derivative 2k+1 is odd. The sequence k_s is unbounded, since a bounded nondecreasing sequence of such representatives would give a positive integer root. For k=k_s>=3 one has k<=2^s-3, since -1 is not a root modulo 2^s. Set m=k^2+2. If a perfect group existed, its odd order is already excluded and in even order v is the full 2-part of M. Because m+k is divisible by 2^s and m-k has 2-adic order one, the identity (m-k)(m+k)=m^2-m+2 gives v>=2^s. Hence only the -k case is possible, but v>=k+3 contradicts (2). For example k=5, m=27 would require v=32 and negative multiplicity in one of the 32 residues.

## A graph obstruction

Suppose now that an odd m>=5 has a perfect B3 set which is a graph A={(b,f(b)): b in B} in G=B times C, where |B|=m. This case is impossible. Necessarily |C|=(m^2-m+2)/2. For fixed b and nonzero u,v in B, the signed values with first coordinate b, other than the member of A itself, give the bijection

    {u,v} -> f(b+u)+f(b+v)-f(b+u+v)-f(b)

from unordered pairs with repetition of B minus {0} onto C minus {0}. The original positive labels are b+u,b+v and the negative label is b+u+v, so the nonzero increments are precisely the proper signed condition. Write F=sum_{x in B} f(x). Summing over ordered pairs (zeros included, contributing zero) gives m(F-mf(b)). The diagonal sum is F-mf(b), because doubling permutes the odd group B. Adding these amounts gives twice the sum over unordered pairs, which equals zero: in a finite abelian group the sum of all elements is killed by two. Thus (m+1)(F-mf(b))=0 for each b.

Subtracting two such identities, and using gcd(m,|C|)=1, shows that all differences f(b)-f(b') are killed by m+1. The bijection shows that these differences generate C. Every prime divisor of |C| must therefore divide m+1; substituting m=-1 modulo such an odd prime into m^2-m+2 gives 4, a contradiction. Thus C is a 2-group. The case C of trivial order is excluded by m>=5. The order-four obstruction makes C elementary abelian. Its size v=(m^2-m+2)/2 exceeds m for m>=5. Applying the preceding two-level residue argument to the C-coordinate rules out both signs. In the +k case the positive background would give m>=v+k (zero background instead gives m=k, incompatible with k^2=m-2). In the -k case the background is >=k and the total is >=(v-1)k>m for m>=5. This proves the graph obstruction. It applies to a specified bijective projection onto an order-m group. No general assertion that such a projection is injective is used.

## All odd cardinalities at least five

The graph hypothesis above is automatic for odd m under perfect support. Consequently every B3 set of odd cardinality m>=5 in every finite abelian group has at least one missing signed value.

First, gcd(m,(m^2-m+2)/2)=1 for odd m. Decompose G=B times C into its Hall factors of the coprime orders m and (m^2-m+2)/2, respectively. Consider characters restricted to B, extended trivially on C. Every nonprincipal such character chi has zero sum on A. To see this, induct on the number of distinct primes dividing its order. Choose one prime p and write chi=alpha+beta where alpha has p-power order and beta has order prime to p. The prime p is odd and divides m. Use the cyclotomic integer ring generated by all the finite character values, and reduce modulo a maximal ideal over p. This produces a field of characteristic p, in which p-power roots of unity equal one since X^(p^a)-1=(X-1)^(p^a). Thus F(chi), its conjugate, F(2chi), and its conjugate reduce to their respective counterparts for beta. If beta is principal all four reduce to m=0. Otherwise beta and 2beta are both nonprincipal characters supported on fewer primes, so induction makes both of their amplitudes zero already in characteristic zero. This argument for conjugates uses reduction of inverse roots of unity individually, without presuming that the chosen ideal is conjugation-invariant.

If F(chi) were nonzero, taking absolute values in (1) and canceling its positive squared modulus in characteristic zero would give the equality of algebraic integers Q(2chi)=(Q(chi)-(2m-2))^2. Reducing that equality modulo the chosen ideal gives 0=4, contradicting p odd. This completes the induction. Finite Fourier inversion on B now shows that all projection multiplicities are equal to m/|B|=1. Hence A is the graph of a function f:B -> C.

Here is a short conclusion which avoids the order-four case. Write T=sum_{a in B} f(a) in C. Weight the exact integer identity g=2*1_S-1_J+(2m-2)*1_A by the C-coordinate, and sum in the fiber with B-coordinate b. The g term has coordinate sum mT, by freely choosing the two positive B-labels. The J=2.A-A term has coordinate sum T, since x -> 2x-b is a permutation of B and the doubled-label parametrization is injective. On the full S term, 2 sum_{c in C} c=0 by inversion. The A term contributes (2m-2)f(b). Therefore

    (m+1)T=(2m-2)f(b) for every b.

All f-differences are killed by 2(m-1), and they generate C by the signed-value bijection in the preceding section. Every odd prime divisor of |C| would divide m-1, which contradicts 2|C|=m^2-m+2=2 modulo that prime. Thus C is a 2-group. For m>=5 it has nontrivial even order. An order-two character of C has real sum k with k odd and nonzero because m is odd. Applying (1) gives k^2=m-2. Take k positive. Now (m-k)(m+k)=2|C| is a power of two. Both factors are positive even integers greater than two for k>=3, but their difference 2k is not divisible by four. Two powers of two greater than two cannot have this difference. This contradiction proves the finite theorem.

Together with the explicit size-three witness, the result identifies the largest possible odd cardinality of a perfect signed B3 packing. The remaining even cardinalities, the quantitative number of missing sites, and the interval covering question have different hypotheses. In particular, absence of complete coverage in the full finite group supplies no strict leading upper coefficient for integer Erdos 241.

The order-four statements and the uniformity of the projection to B were independently checked as written mathematics. The full all-odd-cardinality theorem includes a cyclotomic reduction and a group-valued moment calculation beyond the order-four Lean candidates.

