from fractions import Fraction
import json
from pathlib import Path

PACKET=(((5,9),(10,4),(17,-3),(22,-8)),((8,2),(-1,11),(-4,14),(-13,23)))

def reflected_packet(phase):
    return [[(phase-a,phase-b)for a,b in tile]for tile in PACKET]

def mask_before(cut,phase):
    ts=reflected_packet(phase); occupied=set()
    for t in ts:
        assert len({a+b for a,b in t})==1
        assert sum((Fraction(1,a-b)for a,b in t),Fraction())==0
        least=min(z for e in t for z in e);high=max(z for e in t for z in e)
        for j in range((cut-high)//8-2,(cut-least)//8+2):
            if least+8*j>=cut:continue
            for a,b in t:
                for i,slot in [(a+8*j,0),(b+8*j,1)]:
                    if i>=cut:
                        assert (i,slot)not in occupied
                        occupied.add((i,slot))
    return sum(1<<(2*(i-cut)+s)for i,s in occupied)

def normalized(M,k):
    while M&3==3:M>>=2;k+=1
    return M,k

def states(phase):
    raw=sorted({normalized(mask_before(k,phase),k)[0:1]+(normalized(mask_before(k,phase),k)[1]%8,) for k in range(8)})
    out=set(raw)
    # Include intermediate positions reached while placing complete motifs, including
    # the case when two motifs share a least vertex.
    for M,p in raw:
        for _ in range(5):
            first=0 if not M&1 else 1
            choices=[]
            for es in reflected_packet(phase):
                mn=min(v for e in es for v in e)
                if (p-mn)%8: continue
                T=sum(1<<(2*(a-mn))+0 for a,b in es)+sum(2<<(2*(b-mn)) for a,b in es)
                if not T&M and T&(1<<first):choices.append(T)
            assert len(choices)==1,(M,p,choices)
            M,p=normalized(M|choices[0],p);p%=8;out.add((M,p))
    return sorted(out)

if __name__=='__main__':
    v={str(c):[{'mask':str(m),'cut_mod8':k,'pop':m.bit_count()}for m,k in states(c)]for c in range(8)}
    Path(__file__).with_name('tail_masks.json').write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps(v['0']))
