"""Verify explicit mixed Mordell-Weil-sieve coefficient witnesses with integers."""
import ast
import itertools
import json
import math
from pathlib import Path
from functools import reduce
from operator import xor
from joint import digits,index

def tagged(file,tag):
    return [ast.literal_eval(l[len(tag):]) for l in Path(file).read_text().splitlines() if l.startswith(tag)]

def finite_data(mod):
    out={}
    for name in ('mixed1008.txt','good8.txt'):
        for p,b,n,scale,orders,relations,cells,allowed in tagged(name,'GOOD '):
            if p in out:continue
            size=n//scale;assert size==math.prod(orders)
            H={}
            for j in range(size):
                k=index([mod*u for u in digits(j,orders)],orders,relations)
                H.setdefault(k,j)
            out[p]=(orders,relations,allowed,H)
    return out

def good_certificate(row,group,mod):
    o,r,allowed,H=group
    target=index(row,o,r)
    for a in allowed:
        d=index([x-y for x,y in zip(digits(target,o),digits(a,o))],o,r)
        if d in H:
            w=H[d]
            assert index([x+mod*y for x,y in zip(digits(a,o),digits(w,o))],o,r)==target
            return [target,a,w]
    return None

def test(row,step,gd):
    mod=32*7*(3**(step-1))
    mask=reduce(xor,[(m%2)*b for m,b in zip(row,[20,11,3,97,99,0])]);assert mask in (29,117)
    D=tagged('local32.txt','GEN32 ');xy=[sum(m*r[1][j] for m,r in zip(row,D))%32 for j in (0,1)]
    q2=next((v[:2] for v in tagged('local32.txt','COORD32 ') if v[2]==xy),None)
    if not q2:return None
    if (row[0]-row[3])%4 or (row[1]-row[2]-row[4])%4:return None
    formalfile=f'../../search2/ratio12/formal3/n{step}.txt'
    a=tagged(formalfile,'GROUP ')[0][1];ix=index(row,[v[0] for v in a],[v[1] for v in a])
    q3=next((v[:2] for v in tagged(formalfile,'CELL ') if v[2]==ix),None)
    if q3 is None:return None
    odd={}
    for p,entry in json.loads(Path('../../search2/ratio12/odd/coupled.json').read_text()).items():
        proj=[sum(k*v[i] for k,v in zip(row,entry['generator_columns']))%n for i,n in enumerate(entry['factor_orders'])]
        cell=next((v for v,w in entry['cells_and_complete_coordinates'] if w==proj),None)
        if cell is None:return None
        odd[p]=[proj,cell]
    cert={}
    for p,group in gd.items():
        c=good_certificate(row,group,mod)
        if c is None:return None
        cert[p]=c
    return dict(mask=mask,coefficients=row,modulus=mod,dyadic=[xy,q2],ternary=[ix,q3],odd=odd,good=cert)

def main():
    fixed={29:[823,635,424,883,963,629],117:[1751,1112,1224,1963,1108,219]}
    g=finite_data(6048)
    for mask,row in fixed.items():
        for k in itertools.product(range(3),repeat=6):
            u=[a+2016*b for a,b in zip(row,k)]
            result=test(u,4,g)
            if result:
                print(json.dumps(result,sort_keys=True))
                break
        else:print(json.dumps({'mask':mask,'all_lifts_excluded':True}))
if __name__=='__main__':main()
