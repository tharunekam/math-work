# Fixed points of ascending decimal prime factorizations

A block for a prime p occurring e>0 times is the decimal string for p
followed by the decimal string for e. Concatenating the blocks in ascending
prime order gives exactly the input to the registered decimal interpretation.

## Unrestricted final multiplicity

Write n=F q^e, where q is prime and exceeds every prime factor of F. Write C
for the encoding of F, with C=0 for the empty prefix. If L is the number of
digits of q and B=10^digits(e), the original equality becomes

    F q^e = C B 10^L + B q + e.

For e>=2 one has 10^L<=10q, B<=10e, and e/q<=e. Dividing by q gives
F q^(e-1)<=(100C+11)e. Both q^(e-1)/e and its lower bound using the least
possible q are nondecreasing as e increases for q>=2. Thus testing
successive e up to the first failure of this inequality bounds all
multiplicities for each fixed F. Within each allowable width of q, the
expression Fq^(e-1) is increasing and B+(CB10^L+e)/q decreasing. Integer
binary search locates the sole possible crossing. Divisibility by 2 or 5
forces the same divisor of e whenever it divides F.

Using all 1<=F<=1000000, large_multiplicity.cpp finds exactly one integer
crossing in the complete domain. It is F=32, C=25, e=2, q=9, which fails
the required primality of q. Thus this whole range is excluded for e>=2
without placing a cutoff on the value of n, e, or q. Reproduce with
`g++ -O2 -std=c++17 large_multiplicity.cpp -lgmpxx -lgmp -o large_multiplicity`
and `./large_multiplicity 1000000`.

## Exact suffix join

Split the sorted list of allowed primes into two consecutive parts, with
all right primes >5. Let the products in the two parts be A,B, and their
encodings C,D. Let w be the decimal width of D. For a nonempty right
part, equality requires A = D/B mod 10^w. This residue is well-defined
since gcd(B,10)=1. Enumerate each half separately and match this residue;
check the full integer equality AB=C 10^w+D for every match. For an empty
right part check A=C; for an empty left part set A=1,C=0. Exclude n=1.

The bounded rectangular search in meet-initial.json checks 5,119,999,999
distinct nontrivial prime factorizations over the first 15 primes. The
first seven exponents range from 0 to 4 and the remaining eight from 0
to 3. No combined encoding matches its product. An independent direct
Cartesian product of 4,096 small configurations reproduces the join on
that fixture. Run `python meet_factors.py`.

## Complete smooth-number exclusion

For a prime p with e>0 and d(p)=digits(p), let

    r_p(e) = p^e / 10^(d(p)+d(e)),    r_p(0)=1.

For all e>=0, r_p(e)>=p/10^(d(p)+1), because for e>=1 we have
p^(e-1)>=2^(e-1)>=e>=10^(d(e)-1). If n is a nontrivial fixed point, the
product of all r_p(e) over any finite list containing its entire prime
support is <1. This follows because its positive encoding fits strictly
below 10 raised to its width. For each p separately let N be the product
of all other primes on the list and let D be the sum of d(q)+1 over
those other primes. The lower bounds on their ratios imply

    p^e N < 10^(d(p)+D+d(e)) <= 10^(d(p)+D+1) e.

The ratio p^e/e does not decrease for e>=1. The first exponent violating
this last strict inequality rules out itself and every later exponent.
The program computes these caps using only integers. At a partial
assignment it prunes when the chosen ratios times the lower bounds on
all still unassigned primes reach one. This holds independently in each
half of a suffix join, even when the other half has not yet been fixed.

For primes through 23, the resulting finite box has 652,027,084,799
nontrivial factorizations before pruning. None is a fixed point.
Consequently any fixed point n>=2 has at least one prime factor >23,
without any prescribed upper bound on n or its exponents. Reproduce with
`python smooth_frontier.py --last 23 --split 4`. The smaller independent
P=19 run is also archived.

FactorWitness.lean is a local proof interface for supplying an explicit
witness and independently certified sorted prime factors. The open
existence statement still requires a witness or an existence proof.
