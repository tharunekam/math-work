# Changing the modulus of a Singer Sidon set

Research for w18 / Erdős 552(ii), 4 December 2026. These are mathematical notes,
not a Lean-verified root proof. The formal sum-graph implication in
`lean-work/W18Sidon.lean` passed Lean 4.33.1 in run 47284446108 at source commit
`f8f2642b8a5e651c6df6e51b63812c8982f8730f`; its uniform existence hypothesis is
still unproved. The new elementary relabeling deductions below have mathematical
proofs in these notes, and have not been formalized in Lean.

## Literature boundary: even bounded additive deficit is not a completion theorem

Eberhard and Manners, [The Apparent Structure of Dense Sidon Sets](https://arxiv.org/pdf/2107.05744v3),
EJC 30(1), P1.33 (2023), Section 5, state the completion assertion as
Conjecture 5.1. Conjecture 5.3 concerns a size-p Sidon set in F_p²;
Conjecture 5.4 concerns extending a size-p Sidon set in Z/(p²+p+1) to a
perfect difference set. Thus their explicitly conjectural cases already have
zero or bounded square-root deficit. Corollary 5.5 restricts possible group
orders only assuming Conjecture 5.1. The unconditional Dembowski–Piper
classification used there assumes an actual projective plane with the specified
group action. It does not supply the missing completion.

This distinction matters numerically. Write r=|A| and define the design
deficiency

    δ = N - (r²-r+1).

If r≥√N-C for a fixed C, then δ is merely O_C(r), not bounded. More explicitly,
N≤(r+C)² gives δ≤(2C+1)r+C²-1. At N=p²,r=p, δ=p-1; at
N=p²+p+1,r=p, δ=2p. Results for constant design deficiency therefore do not
automatically establish completion in the regime needed here.

The September 2026 survey by Imre Z. Ruzsa,
[Sidon sets from Erdős and Turán to yesterday](https://doi.org/10.1112/jlms.70702),
Section 2, still states that cyclic Sidon sets of size asymptotic to √N for
every order N are not known. It contrasts this with the easier √(N/2)
scale. A search for later primary work on the two completion conjectures did
not locate a resolution. This search result is not itself a nonexistence theorem.

## A relevant unconditional but narrower obstruction

Daniel M. Gordon,
[Modular Golomb Rulers and Almost Difference Sets](https://arxiv.org/html/2408.16721v3),
revision 11 April 2025, Section III, Theorems 9–10, discusses configuration
deficiency one. For N=k²-k+2, a cyclic Sidon set of size k yields a relative
((N/2),2,k,1) difference set. The quoted Ryser condition requires k-2 to be a
square when N/2 is even, and k to be a square when N/2 is odd. This is an
unconditional arithmetic obstruction. It applies to deficiency one, rather
than the linear deficiency allowed by fixed additive square-root error.

For example, take a prime power q≡3 mod 4 with q>3, and k=q+1.
Then N=q²+q+2 has N/2 odd, so retaining k labels would require q+1 to be a
square. If q is prime, q+1=m² forces q=(m-1)(m+1), hence q=3; therefore
for primes q≡3 mod 4 larger than 3, no arbitrary relabeling can preserve all
q+1 Singer labels at the adjacent larger modulus. This forces at least one
deletion, not an unbounded loss, and does not refute the fixed-C uniform route.

## Elementary obstructions to global relabeling

Let v=q²+q+1 and let D⊂Z/v be a Singer perfect difference set of size q+1.
The following deductions are independent of the conjectural classifications.

### 1. Genuine group homomorphisms cannot change a nearby order densely

Let φ:Z/v→Z/N be a group homomorphism and let B lie in a translate of im φ.
If B is Sidon and has size r, then

    r(r-1)+1 ≤ |im φ| ≤ gcd(v,N).

The first inequality counts zero together with the distinct nonzero ordered
differences of B. The image order divides both v and N, which proves the second.
When N≠v, gcd(v,N)=gcd(v,N-v)≤|N-v|. Consequently

    r(r-1)+1 ≤ |N-v|.

For |N-v|=Θ(qL), with L→∞ and L=o(q), this forces r=O(√(qL))=o(q),
whereas the desired size is asymptotic to q. The obstruction allows arbitrary
deletions and arbitrary choices of labels inside the homomorphic image.
It does not apply to additional labels outside that image.

There is an even simpler statement when every Singer mark must remain distinct.
If ker φ contains a nonzero h, write h=a-b using the perfect-difference property
of D. Then a≠b but φ(a)=φ(b). Thus injectivity on D already forces φ to be
injective on all of Z/v, and hence v divides N. In the interval v/2<N<2v,
this permits only N=v.

### 2. Fixed-cardinality relabeling cannot absorb an unbounded upward gap

An arbitrary relabeling preserves q+1 marks. Suppose subsequent modifications
add at most b net marks, so the result has size at most q+1+b. To reach size
at least √N-C necessarily

    N ≤ (q+1+b+C)².

Writing N=v+t and B=b+C gives the exact necessary inequality

    t ≤ q(1+2B)+B²+2B.

Thus bounded net augmentation, regardless of how all old marks are relabeled,
cannot cover t=Θ(qL) with L unbounded. It needs Θ(L) new marks. This is a
cardinality obstruction, not a proof against trading Θ(L) marks.

For a downward change N=v-t, if the new Sidon set retains r=q+1-a marks,
the difference-packing bound gives

    t ≤ a(2q+1-a).

In particular a≥t/(2q+1), so Θ(qL) compression needs Ω(L) net deletions.
If L=o(q), the necessary count is asymptotically L/2. This is compatible with
the target √N-C and therefore does not rule out a carefully designed trade.

### 3. Affine maps of integer representatives do not repair existing collisions

Choose representatives D⊂{0,...,v-1} and consider their images modulo N.
If x↦ux+β is injective on these marks and the resulting image is Sidon modulo N,
then the original representative set modulo N must already be Sidon: any
nontrivial equality a+b=c+d modulo N survives multiplication by u and translation.
For gcd(u,N)=1 this is an equivalence, so affine changes within the target group
do not create an additional escape from wraparound collisions.

An affine transformation modulo v before choosing representatives can change
which differences wrap. The preceding observation does not dismiss that search.

### 4. Exact wraparound criterion for the same representatives, N≥v

Let P be the positive integer differences between the chosen Singer marks.
They are distinct, and P contains exactly one of d and v-d for every
nonzero residue pair {d,v-d}. For N≥v, the representatives are Sidon modulo N
if and only if

    P ∩ (N-P) = ∅.

Indeed, positive differences are below N and mutually distinct. The only
possible new collision is between a positive difference d and the negative
of another positive difference e; this occurs exactly when d+e=N.
The case d=e=N/2 must also be excluded because strong Sidon includes repeated
summands. Source translations or unit multiplications change P, but must still
meet this exact condition at the new modulus.

There is a useful equivalent condition when N=v+t with t>0:

    d∈P and d>t imply d-t∈P.

To prove necessity, N-d lies in [1,v-1] when d>t. It is not in P by the
wraparound criterion, so it belongs to v-P. Thus d-t belongs to P.
For sufficiency, d,e∈P with d+e=v+t would imply d>t and d-t∈P, but then
e=v-(d-t) also lies in P, contradicting the perfect-difference complement.
Hence every residue class modulo t is occupied by an initial segment of
positive differences. This is an exact test, not a sufficient construction.

At t=1 it forces P={1,...,(v-1)/2}. Thus the same representatives would form
an integer perfect Golomb ruler. Such a ruler has at most four marks; here is
an elementary proof of the needed obstruction. If there are k≥5 marks,
translate so the extreme marks are 0 and m=k(k-1)/2≥10. Difference m-1,
after reflection if necessary, forces mark 1. Marks 2 and m-1 are now
forbidden by uniqueness of difference 1. Difference m-2 therefore forces
mark m-2, producing difference 2. Difference m-4 then forces mark 4:
the alternatives require respectively m-4 (duplicating difference 2),
m-3 (duplicating difference 1), 2, or m-1. Now difference m-5 has no
possible representation. Its lower endpoint lies in {0,1,2,3,4,5}; these
possibilities require respectively m-5 (duplicating difference 3 between
1 and 4), m-4, 2, 3 (duplicating difference 2), m-1, or 5
(duplicating difference 1 between 4 and 5). All are impossible.

Consequently no canonical representatives in one interval of v consecutive
integers, source unit multiplication, or source cyclic cut of any perfect difference set with at least five marks
can retain all its marks as a Sidon set modulo v+1. This is a theorem about
those representatives; it does not prohibit an unrelated nonlinear reassigning
of the marks to new residues. Arbitrarily adding different multiples of v to
individual representatives is also outside this claim; at modulus v+1 that
operation can implement arbitrary pointwise reassignments.

### 5. Even nonlinear maps preserving all ternary sum relations are rigid

Suppose an injective map f:D→Z/N preserves every ternary additive relation
among Singer marks, including repetitions:

    a+b+c=d+e+u in Z/v implies the corresponding equality of images in Z/N.

It then extends, up to translation, to an injective group homomorphism
Z/v→Z/N, so v divides N.

For a proof, use D-D=Z/v and define Φ(a-b)=f(a)-f(b). This is well-defined:
if a-b=c-d, add an arbitrary fixed mark to the equivalent equation a+d=b+c
and apply ternary-relation preservation, then cancel that fixed image.
If x=a-b, y=c-d, and x+y=e-u, the relation a+c+u=b+d+e gives
Φ(x)+Φ(y)=Φ(x+y). Therefore Φ is a homomorphism. For a fixed d₀∈D,
f(d)=Φ(d-d₀)+f(d₀). If Φ has a nonzero kernel element h, express h=a-b;
then f(a)=f(b), contradicting injectivity of f. Hence Φ is injective.

Thus any successful nonlinear global relabeling at a nearby different modulus
must destroy some ternary additive relations of the Singer set. Preserving only
the binary Sidon relations imposes no comparable structure, because those
relations are already all trivial.

## What remains open in this route

The proven obstructions exclude homomorphic or ternary-relation-preserving
transport, bounded-size changes across an unbounded qL gap, and any target-affine
repair of an existing collision. The exact positive-difference criterion also
rules out unchanged representative lifts at the next larger modulus.
They do not exclude nonlinear global relabeling plus Θ(L) trades. No theorem
located establishes such a construction for all sufficiently large orders,
and no unconditional theorem located rules it out at the needed fixed-C scale.
The Eberhard–Manners completion conjecture would rule out the uniform family,
so it must never be used as though it were an established obstruction.
