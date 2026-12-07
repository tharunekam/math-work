"""Find decimal factorization fixed points by an exact suffix residue join."""
import argparse
import json
from collections import defaultdict

PRIMES = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

def configurations(primes, maximum):
    """Return product, decimal encoding, width. Empty encoding has width zero."""
    current = [(1, 0, 0)]
    for prime in primes:
        blocks = [(prime**e, int(f"{prime}{e}"), len(f"{prime}{e}"))
                  for e in range(1, maximum+1)]
        following = current.copy()
        for power, block, width in blocks:
            multiplier = 10**width
            following.extend((n*power, code*multiplier+block, digits+width)
                             for n,code,digits in current)
        current = following
    return current

def search(left, right):
    assert all(gcd10(n) for n,_,_ in right)
    # Eight trailing digits already give narrow candidate buckets at our scale.
    # All segments with more digits share this one join index. The full-width
    # congruence and integer equality are still checked for every coarse match.
    batches = defaultdict(list)
    for n, code, width in right:
        batches[min(width, 8)].append((n,code,width))
    matches=[]
    equal_residues=0
    for key_width, tails in sorted(batches.items()):
        if key_width==0:
            matches.extend((n,code,1,0) for n,code,_ in left if n>=2 and n==code)
            continue
        modulus=10**key_width
        prefixes=defaultdict(list)
        for n, code, _ in left:
            prefixes[n%modulus].append((n,code))
        for n_tail, enc_tail, width in tails:
            residue=enc_tail * pow(n_tail, -1, modulus) % modulus
            full_modulus=10**width
            for n_head, enc_head in prefixes.get(residue,()):
                combined=n_head*n_tail
                if (combined-enc_tail)%full_modulus:
                    continue
                equal_residues+=1
                if combined == enc_head*full_modulus+enc_tail:
                    matches.append((n_head,enc_head,n_tail,enc_tail))
    return matches, equal_residues

def gcd10(n):
    return n%2 and n%5

def direct(left,right):
    return sorted((a,c,b,d) for a,c,_ in left for b,d,k in right
                  if a*b>=2 and a*b==c*10**k+d)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--primes',type=int,default=15)
    parser.add_argument('--split',type=int,default=7)
    parser.add_argument('--left-max',type=int,default=4)
    parser.add_argument('--right-max',type=int,default=3)
    args=parser.parse_args()
    assert 3<=args.split<=args.primes<=len(PRIMES)
    one,two=configurations(PRIMES[:3],3),configurations(PRIMES[3:6],3)
    assert sorted(search(one,two)[0])==direct(one,two)
    left=configurations(PRIMES[:args.split],args.left_max)
    right=configurations(PRIMES[args.split:args.primes],args.right_max)
    matches,count=search(left,right)
    print(json.dumps({'prime_support':PRIMES[:args.primes],
        'prefix_prime_count':args.split,'prefix_max_exponent':args.left_max,
        'suffix_max_exponent':args.right_max,'prefixes':len(left),'suffixes':len(right),
        'factorizations':len(left)*len(right)-1,'nonempty_suffix_residue_matches':count,
        'fixed_points':matches,'naive_small_crosscheck':len(one)*len(two)},sort_keys=True))
if __name__=='__main__':
    main()
