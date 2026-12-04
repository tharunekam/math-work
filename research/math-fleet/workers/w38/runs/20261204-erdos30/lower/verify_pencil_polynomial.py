"""Check the exact polynomial criterion against every cyclic window at q=8."""
from collections import Counter
from math import gcd
import json
from verify_singer_polarity_exact import singer_binary


def main():
    q, modulus = 8, 529
    v = q*q + q + 1
    order = q**3 - 1
    marks = set(singer_binary(q,modulus))
    powers = []
    x = 1
    for _ in range(order):
        powers.append(x)
        x <<= 1
        if x > order:
            x ^= modulus
    assert x==1 and len(set(powers))==order
    logs = {x:i for i,x in enumerate(powers)}
    def power(x,d):
        return powers[logs[x]*d % order] if x else int(d==0)
    def evaluate_s(z):
        result=0
        for e in range(q+1):
            result ^= power(z,e)
        return result
    roots = {x for x in range(order+1) if power(x,q+1)^power(x,q)^1 ==0}
    assert len(roots)==q+1
    labels = {d:evaluate_s(powers[(q-1)*d]) for d in range(1,v)}
    assert set(labels.values())==roots and set(Counter(labels.values()).values())=={q}
    comparisons = 0
    for unit in range(1,v):
        if gcd(unit,v)!=1:
            continue
        # Use the direct geometric mark set for independent window comparisons.
        indicator = [(unit*t%v) in marks for t in range(v)]
        window = [0]*v
        multiplicities = dict.fromkeys(roots,0)
        for length in range(1,v):
            multiplicities[labels[unit*length%v]] += 1
            window = [x+indicator[(t+length)%v] for t,x in enumerate(window)]
            assert min(multiplicities.values())==min(window)
            comparisons += 1
    print(json.dumps({'q':q,'v':v,'primitive_binary_cubic_extension_modulus':modulus,
        'pencil_size':len(roots),'points_per_fiber':q,'generator_length_comparisons':comparisons,
        'checks':'Minimum root multiplicity equals minimum over all translated windows, for every unit and every 1 <= H < v.'},indent=2))

if __name__=='__main__':
    main()
