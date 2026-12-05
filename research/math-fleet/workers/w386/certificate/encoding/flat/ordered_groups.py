"""Replace each ordered proof hint by a small interval of earlier clauses and replay it in isolation."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import gzip,json,struct,sys
from reason_codec import trace,compress,code_stream
from render import HERE

def orders(mode,hs):
    data=gzip.decompress((HERE/(mode+'-topo-order.bin.gz')).read_bytes())
    pos=0;out=[]
    for h in hs:
        n=int.from_bytes(data[pos:pos+2],'little');pos+=2
        row=list(struct.unpack_from('<'+'H'*n,data,pos));pos+=2*n
        assert sorted(row)==sorted(h)
        out.append(row)
    assert pos==len(data)
    return out

def replay(rows,n,plans,width):
    db=[sum(1<<l for l in set(r)) for r in rows]
    total=0;peak=0
    for k,h in enumerate(plans):
        i=n+k;f=db[i];vis=0;conflict=False
        for grp in h:
            for c in range(grp*width,min(i,(grp+1)*width)):
                vis+=1
                s=db[c] & ~f
                if not s:conflict=True;break
                if s&(s-1)==0:f |= 1<<((s.bit_length()-1)^1)
            if conflict:break
        assert conflict,(i,width,len(h))
        total+=vis;peak=max(peak,vis)
    return total,peak

def run(mode):
    rows,n,ng,hs=trace(mode);hs=orders(mode,hs)
    out={}
    for width in (4,8,16,2,32):
        plans=[[v//width for v in h] for h in hs]
        total,peak=replay(rows,n,plans,width)
        streams,first,rules,depth=compress(plans)
        shape=[]
        for low in (5,6,7):
            source,stats=code_stream(streams,first,rules,depth,low,7)
            s='import Init\nnamespace W386Pools\n'+source+'end W386Pools\n'
            shape.append((len(s.encode()),low))
            if len(s.encode())==min(k[0] for k in shape):
                (HERE/f'{mode}-groups{width}.lean').write_text(s)
        path=HERE/f'{mode}-groups{width}.lean'
        out[width]=dict(source_bytes=min(shape)[0],low=min(shape)[1],sha256=sha256(path.read_bytes()).hexdigest(),
            total_visits=total,max_visits=peak,learned=len(hs),base=n,earlier_only=True,full_replay=True)
        print(mode,'group',width,out[width],flush=True)
        (HERE/(mode+'-ordered-groups.json')).write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
