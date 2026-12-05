# The common maximal gap for consecutive odd and even Fibonacci moduli

Let S={F_s+F_t² : s,t≥0} with F₀=0 and F₁=1. For each k≥4 put

    L = F_{2k−1}+F_{k−2}²,    U = F_{2k−1}+F_{k−1}²,    D = F_k F_{k−3}.

Among the residues of S modulo F_{2k}, the open interval (L,U) is the **unique largest cyclic gap**. Modulo F_{2k+1}, the same (L,U) and its reflection are the **unique two largest cyclic gaps**. In both cases the exact distance between endpoints is D. For example k=7 gives L=258,U=297,D=39 for both moduli 377 and 610.

The odd-index result was established in `PRIME-INDEX-MODULAR-GAPS.md`. Its lower endpoint there agrees with this one since F_k²−F_{k−2}²=F_{2k−2}. The upper endpoint is already identical. The new common formula for the width follows by factoring F_{k−1}²−F_{k−2}²=F_{k−3}F_k.

For M=F_{2k}, D/M=F_{k−3}/(F_{k−1}+F_{k+1}) tends to φ⁻³/√5=1−2/√5≈0.1055728090. For M=F_{2k+1} the limit is ≈0.0652475842. On the whole class n≡U mod F_{2k}, **every** prime in any equality n=p+F_s+F_t² satisfies p≥D. When k≥11, the same argument gives p>0.086M in the repeating interval 0.77M≤(n mod M)≤0.78M. The next sections also prove genuine occupancy of every class, for both input parities and any specified square index, when k≥7 is prime.

## Even-index reduction

Set ℓ=2k and M=F_ℓ. The Fibonacci matrix satisfies Q^ℓ≡cI mod M with c=F_{ℓ−1}, and c²≡1 by determinants. For 0≤i<ℓ, cF_i≡(−1)^{i+1}F_{ℓ−i}, using Q^{ℓ−i}≡cQ^{−i}. Consequently **ordinary residues** are exactly F_i for 0≤i<ℓ, together with −F_i for even i in that range. Every listed negative is attained, by translating ℓ−i by ℓ if i>0. The squared residues are exactly F_j² for 0≤j≤k because c²≡1 and F_{ℓ−j}²≡F_j². All combinations of ordinary and squared residues occur, since their indices are independent. For odd ℓ the signed description has two independent signs instead, as shown in the companion proof.

## Rational certificate

The finite cases k=4,…,10 are settled by direct enumeration of complete periods. Now assume k≥11. Write A_i=F_{ℓ−i}, B_j=F_{k−j}². Reuse the invariant band 6179/10000≤u,v≤6182/10000 for u=F_{k−1}/F_k and v=F_{ℓ−1}/M as in the odd proof. The first four positive ordinary coordinates and the tail have the same five bands in units of M/10000:

    [6179,6182], [3818,3821], [2358,2364], [1454,1463], [0,910].

Negative versions are allowed for the second and fourth coordinates. For the tail one may conservatively allow both signs. The identity M=F_k(F_k+2F_{k−1}) gives the first three squared coordinates normalized by M as 1,u²,(1−u)² divided by 1+2u, with the tail bounded above by (2u−1)²/(1+2u). Exact cross-multiplication gives the four squared bands

    [4468,4476], [1704,1712], [648,657], [0,253].

A signed ordinary coordinate plus a nonnegative squared coordinate can meet [0.68,0.792] modulo one only by falling in that interval or its translate [−0.32,−0.208]. There are only five surviving band-and-sign combinations, in integer units:

| Candidate | Exact result |
| --- | --- |
| A₁+B₁ | U |
| A₁+B₂ | L |
| M−A₂+B₁ | U |
| M−A₂+B₂ | L |
| A₃+B₀ | L |

Indeed M−A₂=A₁, while B₀−B₂=F_{2k−2}=A₁−A₃. The bounds put 0.6827M≤L≤0.6839M and 0.7883M≤U≤0.7894M, so (L,U) is empty and has width greater than 0.104M.

The following ordered chains of actual residues cover its complement, from 0 to L and from U to M:

    0, A₅, B₁, A₅+B₁, A₄+B₁, A₃+B₁, B₀, A₅+B₀, A₁, L
    U, M−A₄, M−A₄+B₂, M.

Here A₅/M=5v−3, and A₄ has even original index, so its negative is available. All consecutive differences within either chain are strictly positive and less than 0.095M by the displayed rational bands. The terminal M identifies with 0 in the cyclic order. Thus every other gap has width strictly smaller than U−L. The finite check covers uniqueness as well as emptiness for every exception below the induction cutoff.

## Full occupancy for k prime

Let k≥7 be prime and M=F_{2k}. Fix any residue r mod M, any square index t, and any ordinary progression s=a+6j. Among any 2ω(M)+1 consecutive j, some s satisfies gcd(r−F_s−F_t²,M)=1.

Every prime q|M has Fibonacci zero rank k or 2k. Indeed strong divisibility implies that its least positive zero index divides 2k and divides any other zero index; 1 and 2 are excluded by F₁=F₂=1. As k is coprime to 6, the states (F_s,F_{s+1}) modulo q are distinct over any k successive j. A repeated state would imply q|F_{6(j₂−j₁)} and hence k|(j₂−j₁). For a specified forbidden F_s, Cassini yields a monic quadratic in F_{s+1} with fixed constant term because s has fixed parity, so q excludes at most two members of such a block.

No q dividing M equals 2,3,5,7: these divide respectively F₃,F₄,F₅,F₈ and the Fibonacci gcd with F_{2k} in each case is F₁ or F₂. Hence 11^{ω(M)}≤M. Also F_{2k}<3^k from F_{n+2}<3F_n for n≥3. Thus 2ω(M)<k, so a block of 2ω(M)+1 fits within the rank bound and the union excludes fewer than all its elements.

Choosing a mod6 fixes the parity of F_s freely. With h=F_s+F_t² from an admissible seed, primes p≡r−h mod M yield infinitely many represented n=p+h of either desired parity. The fixed-progression prime number theorem gives asymptotically X/(φ(M)log X) inputs ≤X for each chosen seed, with M fixed. This applies in particular to the endpoint r=U, showing that every representation there needs p≥D while infinitely many inputs of each parity admit a representation with any specified t. For the odd member M=F_{2k+1}, the companion all-classes argument applies whenever 2k+1 itself is prime. The simultaneous gap statements are unconditional in every k≥4.

Finally the two-coordinate covering argument of the companion note now covers *all* Fibonacci indices ℓ→∞. At scale η=max(Y/F_ℓ,1/F_ℓ) there are O((1+log(1/η))²) relevant combinations of macroscopic signed coordinates; all small tails fit intervals of width ηF_ℓ. If Y=o(F_ℓ), a fraction 1−o(1) of entire residue classes require p>Y in every representation. For prime and double-prime indices the all-class argument above also gives infinitely many represented inputs with either parity in each of those classes.

## Exact replay

`node modular-even-gap.mjs` reproduces `modular-even-gap-results.json`. It checks every rational enclosure and signed-band possibility, both chains, the seven finite exceptions, and sample paired periods through k=101. It also independently constructs the raw period and the reduced signed set for each even modulus. All assertions use exact integers.
