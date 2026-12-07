# Two reciprocal scales of true far translations before the signed transition

Keep the many-gap matrices A from d53a071808d56a212321484099e356c4595020b3, choosing the fixed power interval 0<β₁<β₂<1/2. The actual level n=A₂₁ then has two distinct reciprocal unit exponents k,k⁻¹ modulo n with sharply bounded signed distances 16j+O_m(1). Their circular sizes are separated: n^β₁<k<n^β₂ while |k⁻¹|ₙ≥(n−1)/k. Furthermore at radius 16j+2m+2H the true positive translation circle contains the two disjoint arrays

    T^(ak+b),    T^(ak⁻¹+b),        1≤a≤H, −H≤b≤H.

Here 1≤H, 4H<k and 4H(k+1)²<n suffice for large n. Both central signs are reached. All first-array exponents have circular sizes between k−H and H(k+1); every second-array exponent has circular size at least (n−H)/k−H. In particular for H a sufficiently small multiple of √log j on the good blocks, at least a constant times log j distinct far exponents on *each* scale have already entered the ball while the word lengths of every small ±Tᵗ remain exactly |t| and |t|+2 throughout that radius. No assumption on the location of a mode is used.

## Reversing the gaps at the same actual modulus

Let C=[[3,1],[1,0]]. Then B=C² is symmetric and C Tᵀ C⁻¹=T. Hence reversing the gap order gives A′=C Aᵀ C⁻¹. If A=[[x,z],[n,w]], the first column of A′ is (3n+w,n). Since xw−nz=1, the square of its upper entry is k⁻¹ modulo n. For any signed representative d of k⁻¹, kd=1+qn; if |d|< (n−1)/k this would force kd=1, impossible at k>1. Consequently this exponent too has circular size much greater than j. Both conjugate one-translation words have length ≤16j+2m−1 by the exact calculation below. Their projective distances, and thus both signed distances, are ≥16j−O_m(1) by the nontriangular norm bound.

For each array use A T^a A⁻¹ T^b or the same formula with A′. Each has signed length at most 2(8j+m)+a+|b|. Every listed circular exponent has size much larger than the displayed radius when H=O(√log j); hence both signed lifts share a projective spelling containing a rotation. More generally the displayed upper bound for either sign follows by choosing a rotation sign in the written conjugate word. In the first array the ordinary integers ak+b are positive, below n/2 and distinct by k>2H. Within the second array, multiply any congruence by k; the difference (a−a′)+(b−b′)k has magnitude <n so is zero, forcing equal parameters. For a second-array value y, k(y−b)≡a mod n; a<k rules out integer equality k(y−b)=a. Thus every integer representative satisfies |y|≥(n−a)/k−|b|. A cross-array collision would imply ak²+(b−b′)k−a′≡0 mod n. Its magnitude is <n, and integer equality is impossible modulo k. These proofs use the actual composite modulus and require no primality.

## Exact integral cost of a parabolic conjugate

Every gap word A begins in an upper run, ends in Lˢ with s≥2, contains N=6j+m positive letters and has j lower runs. Thus |A|=N+2j=8j+m in the projective and signed integral metrics. Put A=A₀ Lˢ, so A₀ starts and ends upper. Since A⁻¹S=S Aᵀ,

    (A T^h A⁻¹)S = A₀ Lˢ T^h S Rˢ A₀ᵀ
                 = A₀ Lˢ R^(h−1) L R^(s−1) A₀ᵀ,    h≥1.

The middle equality follows by multiplying 2×2 matrices. At h=1 the two lower runs merge. The positive core then has 2N letters and 2j lower runs. For h≥2 it has 2N+h−1 letters and 2j+1 lower runs. In both cases the rightmost positive run is lower, and removing S at the right endpoint saves one marked step. Hence

    |A T A⁻¹| = 2|A|−1,
    |A T^h A⁻¹| = 2|A|+|h|  for |h|≥2.

Negative h follows by inversion. The conjugates are nontriangular, so each integral central sign has the same length. This accounts for the exact cost of the explicit words before reduction; other integral representatives at the finite level might be shorter. At almost every total j, take H≤floor(cη,m√log j/3) and let j be large so that the full radius still lies in the good signed correction window from the many-gap theorem.
