"""Find a common topological order of independent unit propagations that gives shorter hint dictionaries."""
from collections import Counter
from hashlib import sha256
import gzip,json,sys,zlib
from render import HERE
from reason_codec import trace,compress,code_stream
from pack import dependencies


def graph(rows,n,initial):
    graphs=[]
    for k,h in enumerate(initial):
        arcs=dependencies(rows[n+k],h,rows,n+k)
        children=[[] for v in arcs]
        for t,ps in enumerate(arcs):
            for p in ps:children[p].append(t)
        graphs.append(([len(ps) for ps in arcs],children))
    return graphs


def transitions(hs):
    pairs=Counter()
    for h in hs:
        last=-1
        for y in h:
            pairs[(last<<18)+y]+=1
            last=y
    return pairs


def reorder_all(views,edges,freq,pair,approach):
    sequences=[]
    for h,(deg,children) in zip(views,edges):
        deg=deg.copy();ready=[i for i,d in enumerate(deg) if d==0]
        out=[];prev=-1
        while ready:
            def rank(t):
                v=h[t]
                base=pair.get((prev<<18)+v,0)
                if approach=='freq':return freq[v],-v
                if approach=='rare':return -freq[v],-v
                if approach=='recent':return v,0
                if approach=='pairs':return (base if base>=2 else 0),-v
                if approach=='pairfreq':return (base if base>=2 else 0),freq[v],-v
                return (base*1024)//(freq[v]+2)**0.5,freq[v],-v
            j=max(ready,key=rank);ready.remove(j)
            v=h[j];out.append(v);prev=v
            for t in children[j]:
                deg[t]-=1
                if deg[t]==0:ready.append(t)
        assert len(out)==len(h);sequences.append(out)
    return sequences


def bytes_(hs):
    return b''.join(len(h).to_bytes(2,'little')+b''.join(v.to_bytes(2,'little') for v in h) for h in hs)


def main(mode):
    rows,n,ng,h0=trace(mode);g=graph(rows,n,h0)
    freq=Counter(t for h in h0 for t in h)
    candidates={};scores=[]
    def assess(key,h):
        raw=bytes_(h);zz=len(zlib.compress(raw,7));scores.append((zz,key))
        candidates[key]=h
        print(mode,key,zz,flush=True)
    assess('base',h0)
    h_now=h0
    for iteration in range(3):
        pair=transitions(h_now)
        methods=('pairs','pairfreq','discount','freq','rare','recent') if iteration==0 else ('pairs','pairfreq','discount')
        for a in methods:
            key=f'{a}-{iteration}';h=reorder_all(h0,g,freq,pair,a)
            assess(key,h)
        h_now=candidates[min(scores)[1]]
    final=[]
    # Ground-check every selected backward dependency chain and measure the complete exported source.
    for score,key in sorted(scores)[:3]:
        h=candidates[key]
        for k,ids in enumerate(h):
            resol=set(rows[ids[-1]])
            for j in reversed(ids[:-1]):
                piv={x for x in rows[j] if x^1 in resol}
                assert len(piv)==1
                x=piv.pop();resol=(resol|set(rows[j]))-{x,x^1}
            assert set(rows[n+k])==resol
        streams,first,rules,depth=compress(h)
        for low in (6,7,8):
            source,stat=code_stream(streams,first,rules,depth,low,7)
            file='import Init\nnamespace W386Reasons\n'+source+'end W386Reasons\n'
            b=file.encode();s=dict(mode=mode,key=key,low=low,raw=score,bytes=len(b),sha256=sha256(b).hexdigest())
            final.append(s)
            if len(b)==min(j['bytes'] for j in final):
                (HERE/(mode+'-topo-reasons.lean')).write_bytes(b)
                # Record the exact comparator and proof data so downstream kernels can verify the same steps.
                (HERE/(mode+'-topo-order.bin.gz')).write_bytes(gzip.compress(bytes_(h),compresslevel=5,mtime=0))
        print(mode,'actual',key,min(j['bytes'] for j in final),flush=True)
    (HERE/(mode+'-topo.json')).write_text(json.dumps(dict(screen=scores,final=final),indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1])
