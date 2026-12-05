"""Check finite geometric witnesses for both conclusions and both exclusions in H1."""
from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path
from math import comb

POINTS=tuple(range(16))
TRIPLES=tuple(combinations(POINTS,3))
SIGNS={(6,7,8):True,(7,8,9):False,(6,7,9):True,(6,8,9):True,(3,4,5):False,(10,11,12):True,(7,9,10):True}

def examine(mask):
    if mask.bit_length()>len(TRIPLES):
        raise ValueError('Witness supplied more than 560 triple signs')
    sign={t:bool(mask & (1 << i)) for i,t in enumerate(TRIPLES)}
    for t,value in SIGNS.items():
        if sign[t]!=value:raise ValueError(f'Incorrect fixed sign at {t}')
    for q in combinations(POINTS,4):
        turns=[sign[t] for t in combinations(q,3)]
        if sum(x!=y for x,y in zip(turns,turns[1:]))>1:
            raise ValueError(f'Four-point condition failed on {q}')
    def monochromatic(k,value):
        return [S for S in combinations(POINTS,k) if all(sign[t]==value for t in combinations(S,3))]
    def chains(a,b,size,value):
        for mid in combinations(range(a+1,b),size-2):
            vertices=(a,*mid,b)
            if all(sign[t]==value for t in zip(vertices,vertices[1:],vertices[2:])):
                yield vertices
    def pairs(left,right):
        witnesses=[]
        for a,b in combinations(POINTS,2):
            neg=next(chains(a,b,left,False),None);pos=next(chains(a,b,right,True),None)
            if neg and pos:witnesses.append({'negative':neg,'positive':pos})
        return witnesses
    def summary(v):return {'count':len(v),'first':v[0] if v else None}
    return {'packet_count':comb(16,4),'fixed_sign_count':len(SIGNS),
            'mono_true_5':summary(monochromatic(5,True)),'mono_false_5':summary(monochromatic(5,False)),
            'mono_false_6':summary(monochromatic(6,False)),
            'joined_4_4_endpoint_pairs':summary(pairs(4,4)),'joined_5_3_endpoint_pairs':summary(pairs(5,3))}
def validate(records):
    expected={'joined_4_4_only':(False,False,True,False),'joined_5_3_only':(False,False,False,True),
              'positive_five_allowed':(True,False,False,False),'negative_six_allowed':(False,True,False,False)}
    if set(records)!=set(expected): raise ValueError('Expect four named witnesses')
    results={}
    for name,pattern in expected.items():
        info=examine(int(records[name],16))
        keys=['mono_true_5','mono_false_6','joined_4_4_endpoint_pairs','joined_5_3_endpoint_pairs']
        if tuple(info[k]['count']>0 for k in keys)!=pattern:raise ValueError(f'Wrong geometric outcome for {name}: {info}')
        if info['mono_false_5']['count']==0:raise ValueError(f'Missing negative five-set in {name}')
        results[name]=info
    return results
if __name__=='__main__':
    parser=ArgumentParser(description=__doc__);parser.add_argument('witnesses',type=Path)
    print(json.dumps(validate(json.loads(parser.parse_args().witnesses.read_text())),indent=2))
