from math import isqrt

K = {3,5,7,13,127,163,1303,3301,3361,8191}
# A chain ending at an excluded small ordinary prime.
old = [(1531,[55117,31]),(1537,[153701,8539]),(1571,[691241,23]),(1579,[6317]),(1601,[12809]),(1609,[19309,1931]),(1619,[12953]),(1627,[45557,2531]),(1657,[26513,491]),(1697,[13577]),(1699,[20389,2039]),(1721,[96377,16063]),(1747,[27953,1553]),(1753,[7013]),(1777,[7109]),(1787,[1329529,132953,22159,277]),(1811,[14489]),(1867,[44809,4481]),(1873,[44953,19]),(1889,[45337,22669,2267]),(1907,[1807837,903919,11299])]
new = [(1523,[108020109149,29]),(1553,[16733127737]),(1667,[38180969]),(1723,[136992911173]),(1801,[23233706849,4957]),(2003,[250739578049]),(2113,[189662881,94831441,79]),(2131,[33584561,11]),(2161,[14170964957,17]),(2179,[409199473997,17])]
# For singleton chains, the final prime has a saturated ordinary child
# already supplied by another known ordinary prime.
saturated = {1553:(3,5),1667:(3,5),1723:(7,13),2003:(3,5)}

def prime(p):
    return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))

def prime_sieve(p):
    if p < 2: return False
    if p % 2 == 0: return p == 2
    return all(p % d for d in range(3,isqrt(p)+1,2))

for d, chain in old+new:
    assert d % 8 in (1,3)
    assert all(prime(q) and prime_sieve(q) and q not in K|{2,41} for q in chain)
    q = chain[0]
    assert pow(4,d,q) == q-1 and (4**d+1) % q == 0
    assert all((x+1)%y == 0 for x,y in zip(chain,chain[1:]))
    if d in saturated:
        t,s = saturated[d]
        assert t in K and s in K and chain[-1]!=s
        assert (chain[-1]+1)%t == 0 and (s+1)%t == 0
        assert (chain[-1]+1)*(s+1) % (t*t) == 0
    else:
        assert chain[-1] <= 18128
    if (d,chain) in new:
        print(d,chain,'collision '+str(saturated[d]) if d in saturated else 'small forbidden prime')

covered = {d for d,_ in old+new}
need = {d for d in range(1523,1913) if d%8 in (1,3) and prime(d)}
assert need <= covered
assert prime(1913) and 1913%8 in (1,3) and 1913 not in covered
assert len(new)==10
print('eligible primes in [1523,1913):',len(need))
print('new explicit exclusions:',len(new))
print('minimum odd half-exponent prime divisor at least 1913; a >= 3826, conditional on prior hypotheses and lower bound')
