"""Independent exact finite exclusion of bounded jumps for every word length."""
import argparse,bisect,collections,itertools,json,math,time

def signed_motifs(r):
    # Enumerate signs on each half; complementary integer sums are exact.
    common=math.lcm(*range(1,r+1))
    ds=list(range(1,r+1))
    # If a prime power appears in only one denominator that edge is impossible.
    for p in range(2,r+1):
        if any(p%j==0 for j in range(2,math.isqrt(p)+1)):continue
        high=p
        while high*p<=r:high*=p
        while high>1:
            sub=[d for d in ds if d%high==0]
            if len(sub)>1:break
            for d in sub:ds.remove(d)
            high//=p
    m=len(ds)//2
    def signrows(part):
        for signs in itertools.product((-1,0,1),repeat=len(part)):
            yield sum(sign*(common//d)for d,sign in zip(part,signs)),tuple(sign*d for sign,d in zip(signs,part) if sign)
    parts=collections.defaultdict(list)
    for value,signs in signrows(ds[:m]):parts[value].append(signs)
    tiles=set()
    for value,signs in signrows(ds[m:]):
        for prev in parts[-value]:
            signs0=prev+signs
            if not signs0:continue
            M=max(map(abs,signs0))
            # Whole sign pattern as ONE tile. This independently avoids minimal motif factorization.
            mask=sum((1<<(2*(M+d)))+(2<<(2*(M-d)))for d in signs0)
            tiles.add(mask)
    return tiles

def exhaustive(r):
    tiles=signed_motifs(r)
    # Drop a tile if already-discovered disjoint tiles at the same center cover it.
    # Keep all patterns for the reference search. This is slower but independent.
    tiles=sorted(tiles)
    opts=[sum(1<<i for i,t in enumerate(tiles) if(t>>b)&1) for b in range(2)]
    masks=[]
    for base in range(0,4*r+2,8):
        singles=[sum(1<<i for i,t in enumerate(tiles) if t & (1<<(base+b))) for b in range(8)]
        lut=[0]*256
        for i in range(1,256):lut[i]=lut[i&(i-1)]|singles[(i&-i).bit_length()-1]
        masks.append(lut)
    init=9
    layer={(init,0)}
    seen=layer.copy()
    n=0
    # Separate transitions into a path-completing terminal from the initial zero-length path.
    while layer:
        nxt=set()
        for mask,par in layer:
            n+=1
            choices=opts[int(bool(mask&1))]
            tmp=mask
            for lut in masks:
                choices &= ~lut[tmp&255];tmp>>=8
                if not choices or not tmp:break
            while choices:
                bit=choices&-choices;choices-=bit;t=tiles[bit.bit_length()-1]
                v=t|mask;d=0
                while v%4==3:v//=4;d+=1
                par2=(par+d)%2
                # For even L residual slots are [out0, in1] normalized at L.
                # For odd L the residual slots are [in0, out1] normalized at L.
                if (v==9 and par2==0) or (v==6 and par2==1):
                    return dict(radius=r,reachable_endpoint=True,states=n,tiles=len(tiles))
                st=(v,par2)
                if st not in seen:nxt.add(st);seen.add(st)
        layer=nxt
    return dict(radius=r,reachable_endpoint=False,states=n,tiles=len(tiles))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('radius',type=int);a=p.parse_args()
    t=time.monotonic();d=exhaustive(a.radius);d['seconds']=round(time.monotonic()-t,3);print(json.dumps(d))
