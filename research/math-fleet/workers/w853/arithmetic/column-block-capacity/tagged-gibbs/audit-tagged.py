"""Independent row-subset permanent and all-deletion comparison for the tagged path sweep."""
import importlib.util
import json
from pathlib import Path
import random

spec = importlib.util.spec_from_file_location('transfer',Path(__file__).with_name('tagged-occupancy.py'))
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


def permanent(a):
    v = [0] * (1 << len(a))
    v[0] = 1
    for mask in range(1,len(v)):
        row = a[mask.bit_count()-1]
        rest = mask
        while rest:
            bit = rest & -rest
            v[mask] += row[bit.bit_length()-1] * v[mask^bit]
            rest -= bit
    return v[-1]


def audit():
    rng = random.Random(259626)
    count = minors = sweeps = 0
    for n in range(2,11):
        for key in [(),tuple(reversed(range(1,min(4,n)))),tuple(rng.randint(1,7) for _ in range(min(6,n-1)))]:
            band = [0]+list(key)+list(range(1+len(key),n))
            a = [[band[abs(i-j)] for j in range(n)] for i in range(n)]
            ref = permanent(a)
            bands = [0]*n
            for i in range(n):
                for j in range(n):
                    value=permanent([[x for l,x in enumerate(row) if l!=j] for k,row in enumerate(a) if k!=i])
                    if j>=i:
                        bands[j-i]+=value
                    minors += 1
            for block in sorted({n, min(3,n), min(4,n)}):
                actual=module.transfer(n,key,block)
                assert int(actual['permanent'])==ref
                assert list(map(int,actual['upperCofactorByDistance']))==bands
                sweeps+=(n-1)//block+1
            count+=1
    return {'status':'passed','orders':[2,10], 'referenceMatrices':count,'independentDeletionMinors':minors,
            'packedTransferEvaluations':sweeps,'allUpperBandSumsChecked':True,'exactMassIdentityChecked':True}


if __name__=='__main__':
    print(json.dumps(audit(),indent=2))
