"""Independently compare bit guards against individual radix digits, then check the original witness."""
from hashlib import sha256
from pathlib import Path
import json
import re

here = Path(__file__).resolve().parent

def guard(k, cap, n, val):
    high = 1 << k
    base = 2 * high
    ones = (base**n - 1) // (base - 1)
    flags = high * ones
    return cap < high and (val & flags) == 0 and ((val + (high - 1 - cap) * ones) & flags) == 0

def naive(base, cap, n, val):
    for _ in range(n):
        val, rem = divmod(val, base)
        if rem > cap:
            return False
    return True

def main():
    original = json.loads((here/'finite-validation.json').read_bytes())
    counts=[]
    for k in range(4):
        high, base = 1 << k, 2 << k
        for n in range(5):
            count = passed = 0
            for cap in range(high):
                for val in range(base**n):
                    actual = guard(k, cap, n, val)
                    assert actual == naive(base, cap, n, val), (k,cap,n,val)
                    count += 1
                    passed += actual
            counts.append(dict(k=k, n=n, radix=base, total=count, passed=passed))
    assert counts == original['rows']
    assert sum(xs['total'] for xs in counts)==578677
    assert sum(xs['passed'] for xs in counts)==10855
    sample = (here/'Guarded139.lean').read_bytes()
    text=sample.decode()
    def pairs(name):
        line=re.search('_'+name+r' : Profile := \[(.*?)\]',text)[1]
        return [(int(i),int(weight)) for i,weight in re.findall(r'\((\d+),(\d+)\)',line)]
    entries, caps = pairs('sites'), pairs('caps')
    k, full, digits = sum(w for i,w in entries).bit_length(), 0, 0
    for i,w in entries:
        full+=w << ((k+1)*i)
    declared=re.search(r'guardedCyclicOK (\d+) (0x[0-9a-f]+)',text)
    assert (k,full)==(int(declared[1]),int(declared[2],16))
    base=2 << k
    for prime, cap in caps:
        row=[sum(w for i,w in entries if i%prime==residue) for residue in range(prime)]
        assert max(row)<=cap
        reduced=full%(base**prime-1)
        assert reduced==sum(x<<((k+1)*residue) for residue,x in enumerate(row))
        assert guard(k,cap,prime,reduced)
        digits+=prime
    assert len(caps)==28 and digits==2086
    print(json.dumps({'exhaustive_comparisons':578677,'positive':10855,'sample_sha256':sha256(sample).hexdigest(),
                      'original_prime_rows':len(caps),'original_residue_digits':digits},sort_keys=True))
if __name__=='__main__':
    main()
