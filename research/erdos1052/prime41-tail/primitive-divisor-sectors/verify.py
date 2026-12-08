"""Finite, exact replay of the signed primitive-divisor sector arithmetic."""
from itertools import combinations, product
from fractions import Fraction
from math import comb, gcd, prod
import json


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def primes_and_powers(n):
    factors = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors.append((p, e))
        p = 3 if p == 2 else p+2
    if n > 1:
        factors.append((n, 1))
    return factors


def divisors(n):
    result = [1]
    for p, a in primes_and_powers(n):
        result = [d*p**i for d in result for i in range(a+1)]
    return sorted(result)


def mobius(n):
    f = primes_and_powers(n)
    return 0 if any(e > 1 for _, e in f) else (-1)**len(f)


def chi(n):
    check(n % 8 in (1, 3), "residue outside the designated divisor family")
    return 1 if n % 8 == 1 else -1


def F(d, sign):
    return (1 << d) + sign * (1 << ((d+1)//2)) + 1


def primitive(d, sign):
    ds = divisors(d)
    mu = mobius(d)
    num = den = 1
    partial_binary_exponent = 0
    lowest_k = None
    lead = None
    for k in ds:
        t = d//k
        weight = mobius(t)
        if not weight:
            continue
        signed = sign*chi(t)
        raw = F(k, signed)
        if weight > 0:
            num *= raw
        else:
            den *= raw
        if k > 1:
            partial_binary_exponent += weight*k
            if lowest_k is None:
                lowest_k = k
                lead = weight*signed
    G, remainder = divmod(num, den)
    check(not remainder and G >= 1, "signed Möbius product is not a positive integer")
    phi = d
    for p, _ in primes_and_powers(d):
        phi -= phi//p
    check(partial_binary_exponent == phi-mu, "incorrect dyadic exponent")
    eps = mu if sign*chi(d) == 1 else 0
    # C = G / (2^(phi-mu) * 5^eps).
    Cn = G * (5 if eps == -1 else 1)
    Cd = (5 if eps == 1 else 1) << (phi-mu)
    check((Cn > Cd) - (Cn < Cd) == lead, "leading coefficient does not predict side")
    check(G % 5 != 0, "primitive sector retained the initial supplier five")
    if all(p >= 1523 for p, _ in primes_and_powers(d)):
        check(G > 1, "admissible primitive factor is trivial")
        # |log C| <= |C-1| / min(C,1) by integrating 1/x on the segment.
        check((abs(Cn-Cd) << 761) < 4*min(Cn, Cd), "logarithmic perturbation bound")
        check((Cn << 755) > ((1 << 755)-1)*Cd, "Euler lower window")
        anchors = (3,5,7,13,127,163,1303,3301,3361,8191)
        check(200000 * Cn * prod(anchors) < 100006 * Cd * prod(p+1 for p in anchors),
              "Euler upper window")
    return G, eps, lead, lowest_k


def support_example(u, known_repeated=None):
    ds = [d for d in divisors(u) if d > 1]
    sectors = {}
    for d in ds:
        for s in (-1, 1):
            sectors[d,s] = primitive(d,s)[0]
    supplier = (1 << (2*u)) + 1
    check(prod(sectors.values())*5 == supplier, "primitive product reconstruction failed")
    # Independent sign-by-sign reconstruction, including the cancelled d=1 factor.
    for d in ds:
        for s in (-1, 1):
            rebuilt = F(1, s*chi(d))
            for k in divisors(d):
                if k != 1:
                    rebuilt *= sectors[k,s*chi(d//k)]
            check(rebuilt == F(d,s), "lower divisors in wrong signed sector")
    squarefree = None
    if known_repeated is not None:
        check(supplier % known_repeated**2 == 0, "invalid squareful negative control")
        squarefree = False
    elif u <= 27:
        factors = primes_and_powers(supplier)
        check(prod(p**e for p,e in factors) == supplier, "incomplete trial factorization")
        squarefree = all(e == 1 for _,e in factors)
    pairs = [(a,b,gcd(sectors[a],sectors[b])) for a,b in combinations(sectors,2)]
    bad = [g for _,_,g in pairs if g > 1]
    if squarefree is True:
        check(not bad, "squarefree supplier with overlapping sectors")
    if known_repeated is not None:
        check(any(g % known_repeated == 0 for g in bad),
              "negative control failed to expose cross-sector overlap")
    return {"u":u, "signed_sectors":len(sectors), "pairs":len(pairs),
            "supplier_squarefree_certified":squarefree, "overlaps":bad}


def logarithm_guards():
    # Consecutive odd indices in the two allowed residue classes modulo eight.
    tails = {}
    for k0 in (1,3):
        numerator = sum(Fraction(1, 1 << (j//2)) for j in range(2,9,2)
                        if (k0+j)%8 in (1,3))
        tails[str(k0)] = numerator / (1-Fraction(1,16))
    check(tails == {"1":Fraction(3,5), "3":Fraction(1,5)}, "wrong geometric tail")
    # For 0<t<=1/16, the two integral bounds on |log(1 +/- t + t^2/2)|
    # give (9/10)t < |log c| < (11/10)t. Test the uniform endpoint bounds:
    t = Fraction(1,16)
    check(1/(1+t+t*t/2) > Fraction(9,10), "plus log lower estimate")
    check(1+t/2 < Fraction(11,10), "plus log upper estimate")
    check(1-t/2 > Fraction(9,10), "minus log lower estimate")
    check(1/(1-t) < Fraction(11,10), "minus log upper estimate")
    check(Fraction(9,10) > Fraction(11,10)*max(tails.values()), "sign margin")
    check(Fraction(11,10)*(1+max(tails.values())) < 4, "global log magnitude")
    K=(3,5,7,13,127,163,1303,3301,3361,8191)
    euler=Fraction(2*prod(K), prod(p+1 for p in K))
    # If |log C|<4/2^761, then C<1/(1-4/2^761) via exp(x)<=1/(1-x).
    x = Fraction(4,1<<761)
    check(1-x > 1-Fraction(1,1<<755), "global lower endpoint")
    check(euler/(1-x) < Fraction(100006,100000), "global cap")
    return {"tail_multipliers":{k:str(v) for k,v in tails.items()},
            "first_minus_worst_tail":str(Fraction(9,10)-Fraction(11,10)*max(tails.values())),
            "euler_ceiling_before_perturbation":str(euler)}


def inverse_five():
    S=10**30
    slope=357552004618083693165971307522
    five=321928094887362347870319429489
    width=86559105706133573143891833
    z=1
    for v in range(2010):
        # 8*41^v/5 belongs to [2^k,2^(k+1)); compare both adjacent ratios.
        k=(8*z//5).bit_length()-1
        check(5*(1<<k) <= 8*z < 5*(1<<(k+1)), "incorrect bracketing shift")
        pass_shifts=[]
        for shift in (k-3,k-2):
            nn=z << max(0,-shift)
            dd=5 << max(0,shift)
            if (nn << 755) > ((1<<755)-1)*dd and nn*100000 < 100006*dd:
                pass_shifts.append(shift)
        residue=(slope*v-five)%S
        if v < 2009:
            check(not pass_shifts, "unexpected inverse-five hit")
            check(width+2 < residue and residue+v+3 < S,
                  "inverse-five widened rotation guard")
        else:
            check(pass_shifts == [10761], "claimed first hit not reproduced")
            check(residue == 49182842777222566037382209, "first-hit cell")
        z *= 41
    return {"exponents_excluded":2009, "first_exponent":2009, "binary_shift":10761,
            "scaled_residue":residue}


def count_profile(fac):
    u=prod(p**e for p,e in fac)
    ds=[d for d in divisors(u) if d>1]
    observed=[0,0,0]
    bonus=0
    for d in ds:
        mu=mobius(d)
        pmin=primes_and_powers(d)[0][0]
        is_prime = primes_and_powers(d) == [(d,1)]
        k0 = min(k for k in divisors(d) if k>1 and mobius(d//k))
        for s in (-1,1):
            eps = mu if s*chi(d)==1 else 0
            lead=mobius(d//k0)*s*chi(d//k0)
            if not eps and (lead==1 or is_prime):
                observed[0]+=1
            elif eps==-1:
                observed[1]+=1
            elif eps==1:
                observed[2]+=1
        if mu and not is_prime and mu*chi(pmin)>0:
            bonus+=1
    k=len(fac)
    tau=prod(e+1 for _,e in fac)
    # With the smallest prime fixed, parity splits the subsets of the larger
    # primes evenly. For chi=-1 the even empty subset is the excluded singleton.
    negative_before_last = sum(chi(p) == -1 for p, _ in sorted(fac)[:-1])
    check(bonus == 2**(k-1) - 1 - negative_before_last,
          "closed count of composite squarefree bonuses")
    H=tau-2**k+k+bonus
    check(H == tau - 2**(k-1) + k-1 - negative_before_last,
          "closed count of strong groups")
    check(H >= tau - 2**(k-1), "uniform strong group count")
    M=2**(k-1)
    L=M-1
    check(observed == [H,M,L], "count of strong/shifted/inverse-shifted sectors")
    masks=0
    smallest=None
    for i in range(min(H,4)+1):
        for j in range(min(M,4-i)+1):
            for l in range(min(L,4-i-j)+1):
                objective=1047649*(H-i)+806816*(M-j)+2009*(L-l)
                smallest=objective if smallest is None else min(smallest,objective)
                masks+=comb(H,i)*comb(M,j)*comb(L,l)
    check(masks==sum(comb(H+M+L,t) for t in range(min(H+M+L,4)+1)),
          "four-anchor count omitted a marked-sector subset")
    formula=(2009*max(H+M+L-4,0) + 804807*max(H+M-4,0) + 240833*max(H-4,0))
    check(smallest==formula, "three-weight bound")
    return {"u":u, "tau":tau,"omega":k, "strong":H,"shifted":M,"inverse_shifted":L,
            "negative_residues_before_largest":negative_before_last,
            "bonus":bonus,"anchor_subsets":masks, "valuation_minimum":formula}


def main():
    toy=[3,9,17,19,27,51,57,81,153,289,323,513,969,2601,8721]
    support=[support_example(u) for u in toy]
    support.append(support_example(17*137, known_repeated=137))
    eligible=[1523,1553,1523**2,1553**2,1523*1531,1523*1553,1553*1609]
    eligible_records=[]
    for d in eligible:
        for s in (-1,1):
            G,eps,lead,k0=primitive(d,s)
            eligible_records.append({"d":d,"sign":s,"epsilon":eps,"log_sign":lead,
                                     "least_index":k0,"primitive_bits":G.bit_length()})

    profiles=[]
    for k in range(1,5):
        for ps in combinations([3,17,19,41],k):
            for exponents in product([1,2],repeat=k):
                profiles.append(count_profile(list(zip(ps,exponents))))
    residue_profiles = 0
    for k in range(1,13):
        for signs in product((-1,1),repeat=k):
            bonus = sum(comb(k-i-1,j) for i in range(k) for j in range(1,k-i)
                        if (-1)**(j+1)*signs[i] == 1)
            check(bonus == 2**(k-1)-1-signs[:-1].count(-1), "closed bonus parity count")
            residue_profiles += 1
    return {"scope":"exact finite checks of conditional primitive-sector estimates",
            "normalized_eligible_factors":eligible_records, "toy_suppliers":support,
            "exact_log_bounds":logarithm_guards(), "inverse_five":inverse_five(),
            "division_profiles":len(profiles), "bonus_profiles":sum(p["bonus"]>0 for p in profiles),
            "ordered_residue_profiles_for_closed_bonus":residue_profiles,
            "represented_anchor_subsets":sum(p["anchor_subsets"] for p in profiles),
            "sample_profiles":[p for p in profiles if p["u"] in (3,9,51,153,289,969,2601)],
            "registered_uniform_upper_bound":"open"}


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
