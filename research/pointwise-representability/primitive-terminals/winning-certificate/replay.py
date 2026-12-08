"""Replay the full finite proof certificate for the winning input class."""
import json
from pathlib import Path

M, C, limit = 3129357, 1783397, 14818

def orbit(base, modulus):
    result = set()
    value = 1 % modulus
    while value not in result:
        result.add(value)
        value = value * base % modulus
    return result

def verify(shape):
    a,b,z=shape['alpha'],shape['beta'],shape['gap_mod_eight']
    assert z==(7-a-b)%8
    rules,words=shape['rules'],[int(x,16) for x in shape['words']]
    assert len(words)==116 and len(rules)<128
    for m,r in rules:
        assert m>0 and M%m==0 and 0<=r<m
        assert all((a*x+b*y+r)%m != C%m
                   for x in orbit(9,m) for y in orbit(25,m))
    blocked=witnessed=0
    for i,t in enumerate(range(z,limit,8)):
        code=(words[i//16]>>(15*(i%16))) % 32768
        if code<128:
            assert code<len(rules)
            m,r=rules[code]
            assert t%m==r
            blocked+=1
        else:
            x,y=(code-128)%128,(code-128)//128
            assert x*x+y*y==t
            witnessed+=1
    return {'shape':[a,b],'obstruction_rows':len(rules),
            'checked_gaps':blocked+witnessed,'modular_exclusions':blocked,'norm_witnesses':witnessed}

if __name__=='__main__':
    records=json.loads(Path(__file__).with_name('certificates.json').read_text())
    print(json.dumps([verify(s) for s in records],indent=2))
