"""Recheck all 6,350,400 index pairs in each mark orientation by donor-first bitsets."""
import json
from pathlib import Path
import numpy as np
from verify import K,residue_tables

ROOT=Path(__file__).resolve().parent


def short_period(t,x):
    for d in range(1,K+1):
        if K%d==0 and np.array_equal(t,np.tile(t[:d],K//d)) and np.array_equal(x,np.tile(x[:,:d],(1,K//d))):return d
    raise AssertionError('missing period')


def compact(cells):
    diag={(j,j) for j in range(K)}
    last={(j,K-1) for j in range(K)}
    hasdiag=diag<=cells
    haslast=last<=cells
    rem=cells-(diag if hasdiag else set())-(last if haslast else set())
    assert len(rem)<50
    return dict(all_diagonal=hasdiag,all_donor_minus_one=haslast,other=sorted([list(x) for x in rem]))


def main():
    ps=json.loads((ROOT/'cross-summary.json').read_text())['primes']
    dense=[];sparse=[]
    for p,qr,seeds in residue_tables(ps):
        h=[short_period(t,x) for t,x in seeds]
        (dense if p<=4000 else sparse).append((p,qr,seeds,h))
    found={}
    raw=np.load(ROOT/'cross.npz')
    for r in (0,1):
        for d in (0,1):
            for s in range(5):
                masks=[(1<<K)-1]*K
                for p,qr,seeds,h in dense:
                    ts=seeds[r][0][:h[r]];b=(12*ts+7)%p;c=(12*ts*ts+19*ts+8)%p
                    masks2=[]
                    mult=((1<<K)-1)//((1<<h[r])-1)
                    for xx in seeds[d][1][s,:h[d]]:
                        vals=((1+xx)*((1+xx*b)%p)%p)*((1+xx*c)%p)%p
                        masks2.append(int.from_bytes(np.packbits(qr[vals],bitorder='little').tobytes(),'little')*mult)
                    masks=[v&masks2[k%h[d]] for k,v in enumerate(masks)]
                jj=[];kk=[]
                for k,v in enumerate(masks):
                    while v:
                        bit=v&-v
                        jj.append(bit.bit_length()-1);kk.append(k);v-=bit
                j=np.array(jj,dtype=np.int64);k=np.array(kk,dtype=np.int64)
                for p,qr,seeds,h in sparse:
                    t=seeds[r][0][j];xx=seeds[d][1][s,k]
                    vals=((1+xx)*((1+xx*(12*t+7))%p)%p)*((1+xx*((12*t*t+19*t+8)%p))%p)%p
                    allow=qr[vals]
                    j,k=j[allow],k[allow]
                key=f'{r}{d}{s}'
                cells=set(zip(j.tolist(),k.tolist()))
                j0,k0=raw[key]
                assert cells==set(zip(j0.tolist(),k0.tolist()))
                found[key]=compact(cells)
    (ROOT/'residue-classes.json').write_text(json.dumps(found,indent=1)+'\n')
    print('Independent donor-first replay matched all 20 complete index-pair sets and compact representations.')

if __name__=='__main__':main()
