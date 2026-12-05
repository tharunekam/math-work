"""Construct small integer witnesses by joining two sets with separated slopes."""
from itertools import accumulate, combinations
from pathlib import Path
import json

here=Path(__file__).resolve().parent

def join(left,right,above):
    # The slope across any left-to-right segment lies above (or below) all
    # slopes internal to either part. Every cross triple then has a fixed sign.
    slopes_left=[b-a for a,b in zip(left,left[1:])]
    slopes_right=[b-a for a,b in zip(right,right[1:])]
    span=max([abs(d) for d in slopes_left+slopes_right]+[1])
    gap=(2*(len(left)+len(right))+1)*span*(1 if above else -1)
    return tuple(accumulate(slopes_left+[gap]+slopes_right,initial=0))

def enumerate_sets():
    # The state is the longest cup, longest cap, and all consecutive turns.
    table={1:{(1,1,0):(0,)}}
    for n in range(2,16):
        out={}
        for a in range(1,n):
            b=n-a
            for (ca,da,wa),pa in table[a].items():
                for (cb,db,wb),pb in table[b].items():
                    for above in (False,True):
                        u,v=(ca+1,db+1) if above else (cb+1,da+1)
                        cup,cap=max(ca,cb,u),max(da,db,v)
                        if cup>=5 or cap>=6 or (u>=4 and v>=4) or (u>=3 and v>=5):
                            continue
                        word=wa|(wb<<a)
                        if a>=2 and above:word |= 1<<(a-2)
                        if b>=2 and not above:word |= 1<<(a-1)
                        key=cup,cap,word
                        if key not in out:out[key]=join(pa,pb,above)
        table[n]=out
        print(n,len(out),flush=True)
    return table[15]

def desired(case,deleted):
    units=[(6,True),(7,True),(5,False),(8,False),(2,case==3),(11,case!=1)]
    return [(a-int(deleted<a),sign) for a,sign in units if deleted not in (a,a+1,a+2)]

def semantic(y):
    def area(a,b,c):
        return (b-a)*(y[c]-y[a])-(c-a)*(y[b]-y[a])
    colors={t:area(*t)>0 for t in combinations(range(15),3)}
    assert all(area(*t) for t in colors)
    sets={}
    for length,color in [(3,True),(4,True),(4,False),(5,True),(5,False),(6,False)]:
        chains=[t for t in combinations(range(15),length)
                if all(colors[s]==color for s in zip(t,t[1:],t[2:]))]
        sets[length,color]={(p[0],p[-1]) for p in chains}
    assert not (sets[5,True] or sets[6,False] or sets[4,True]&sets[4,False] or sets[3,True]&sets[5,False])
    assert sets[5,False]
    return sum(int(colors[a,a+1,a+2])<<a for a in range(13))

def main():
    items=enumerate_sets()
    matches={}
    for case in (1,2,3):
        for deleted in range(16):
            need=desired(case,deleted)
            options=[(max(map(abs,ys)),w,ys) for (_,cap,w),ys in items.items()
                     if cap==5 and all(bool(w&(1<<a))==color for a,color in need)]
            if options:
                _,word,ys=min(options)
                assert semantic(ys)==word
                matches[f"{case}-{deleted}"]=ys
    print(len(matches),"constructive models",flush=True)
    (here/"separated-planar.json").write_text(json.dumps(matches,indent=2)+'\n')
if __name__=='__main__': main()
