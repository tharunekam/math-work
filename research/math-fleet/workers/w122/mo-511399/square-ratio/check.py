from math import isqrt
from pathlib import Path
from collections import Counter
import json
from pairs import pair_inputs,smallest_factors

def main():
    table=smallest_factors(192)
    sets=0
    for q in range(2,97):
        for p in range(1,min(13,q)):
            from math import gcd
            if gcd(p,q)!=1: continue
            lb=(q*q-p*p)**2+1-2*(p*p+q*q)
            bound=max(0,lb//(4*p*p*q*q))
            brute=[x for x in range(1,bound+1) if (lambda z: isqrt(z)**2==z)((p*p*x+1)*(q*q*x+1))]
            assert brute==pair_inputs(p,q,table),(p,q,brute)
            sets+=1
    pilot=[json.loads(line) for line in Path('pilot.jsonl').read_text().splitlines()]
    native=[list(map(int,line.split())) for line in Path('pilot-native.tsv').read_text().splitlines()]
    assert [[p,q]+xs for p,q,xs in pilot]==native
    a=Counter(json.loads(Path('pilot-hist.json').read_text()))
    actual={int(k):int(v) for k,v in (line.split() for line in Path('pilot-native.hist').read_text().splitlines())}
    assert {int(k):v for k,v in a.items()}==actual
    print(json.dumps({'bounded_direct_square_root_oracles':sets,'independent_python_vs_cpp_pairs':sum(actual.values()),'positive_multiple_input_pairs':len(native),'control_p_q_marks':[1,56,3,783]},indent=2))
if __name__=='__main__': main()
