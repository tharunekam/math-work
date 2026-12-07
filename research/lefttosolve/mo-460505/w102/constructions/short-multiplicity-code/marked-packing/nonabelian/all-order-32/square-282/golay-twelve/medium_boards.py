"""Prepare original-coordinate compatible A/B pencils to test all three remaining maximum pencils."""
from quotient23 import *
from itertools import permutations

def map_for(w):
    for a,b in permutations(range(1,27),2):
        out=[]
        for n in range(27):
            s=0
            for i,c in enumerate([w,a,b]):
                for _ in range(n//3**i%3):s=add(s,c)
            out.append(s)
        if len(set(out))==27:return out

def main():
    base=json.loads((ROOT/'golay-support.json').read_bytes());labs=[canon(h//27) for h in base['projective_ray_numbers'][3:]];open_cases=json.loads((ROOT/'two-medium-quotient.json').read_bytes());docs=[]
    for media in [41,136,459]:
        w=canon(media//27);g=map_for(w);reindex=lambda b:mask(g[n] for n in range(27) if b>>n&1)
        for i,x in enumerate(open_cases['cases']):
            witness=x['one_compatible_layout']
            if not witness:continue
            T=mask(set(range(27))-set(g[q] for q in x['holes']));a=list(map(reindex,witness['seven_A_triples']));b=list(map(reindex,witness['five_B_triples']));p=list(map(reindex,witness['three_maximum_B_pairs']));common=reindex(witness['A_B_pair']);
            docs.append({'medium':media,'class':i,'T':T,'A_triples':a,'B_triples':b,'AB_pair':common,'B_pairs':p,'light_directions':labs})
    (ROOT/'medium-seeds.json').write_text(json.dumps(docs,separators=(',',':'))+'\n');
    with (ROOT/'medium-seeds.txt').open('w') as out:
        for r in docs:print(*[r['medium'],r['class'],r['T'],*r['A_triples'],*r['B_triples'],r['AB_pair'],*r['B_pairs'],*r['light_directions']],file=out)
    print(len(docs),'three-maximum search inputs')
if __name__=='__main__':main()
