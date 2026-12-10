"""Independent numerical replay of the exact H3 tape (no Lean/stock claim)."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json, re, sys, time
raw=Path(sys.argv[1]).read_bytes()
assert sha256(raw).hexdigest()=='944677081cafb6f018a721350077fc05dde9f57ac9c85505421d32467629820a'
s=raw.decode(); suffix=s[s.index('namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21'):]
# Parse the actual private page/word selector definitions, not a guessed table layout.
definitions={}
for name,expr in re.findall(r'^private def ([tw]\d+) \(i : Nat\) : Nat := (.+)$',suffix,re.M):
    ts=re.findall(r'0x[0-9a-f]+|\d+|[tw]\d+|if|then|else|i|[()<]',expr)
    assert ''.join(ts)==''.join(expr.split()), name
    it=iter(ts)
    def parse(t):
        if t=='(':
            result=parse(next(it)); assert next(it)==')'; return result
        if t=='if':
            assert next(it)=='i' and next(it)=='<'; k=int(next(it)); assert next(it)=='then'
            a=parse(next(it)); assert next(it)=='else'; b=parse(next(it)); return ('if',k,a,b)
        if t[0] in 'tw':
            assert next(it)=='i'; return ('ref',t)
        return ('num',int(t,0))
    definitions[name]=parse(next(it)); assert next(it,None) is None

def eval_expr(expr,i):
    kind=expr[0]
    if kind=='num':return expr[1]
    if kind=='ref':return eval_expr(definitions[expr[1]],i)
    return eval_expr(expr[2] if i<expr[1] else expr[3],i)

def field(offset,width):
    j,bit=divmod(offset,2048); page=eval_expr(definitions['t0'],j)
    if bit+width>2048:page|=eval_expr(definitions['t0'],j+1)<<2048
    return (page>>bit)&((1<<width)-1)

def word(i):
    return (eval_expr(definitions['w0'],i//16)>>(105*(i%16)))&((1<<105)-1)

def decode(off):
    dest=field(off+1,8) if field(off,1) else None
    tag=off+1+(8 if dest is not None else 0); head=field(tag,2); x=tag+2
    if head==0:
        slot=field(x,8); j=x+8
        if field(j,1)==0:return dest,'reference',(slot,word(field(j+1,1))),j+2
        if field(j+1,1)==0:return dest,'reference',(slot,word(2+field(j+2,4))),j+6
        return dest,'reference',(slot,word(field(j+2,11))),j+13
    if head==1:return dest,'mark',(field(x,5),),x+5
    if head==2:return dest,('short' if field(x,1)==0 else 'branch'),(field(x+1,5),),x+6
    if field(x,1)==0:return dest,'edge',(field(x+1,5),field(x+6,5)),x+11
    if field(x+1,1)==0:return dest,'three',(),x+2
    return dest,('adjacent' if field(x+2,1)==0 else 'high'),(field(x+3,5),field(x+8,5)),x+13

N=21; ALL=(1<<N)-1
stats=Counter(); dfs_by_depth=Counter(); cache={}; maxlive=0; maxdepth=0
# A board is the 21 adjacency row masks and degree-two marks. All are finite labelled graphs.
def indices(mask):
    while mask:
        b=mask&-mask; yield b.bit_length()-1; mask-=b

def endpoint_sweep(rows,start,active,kind):
    # Exact full union of endpoints, independently enumerating every simple path.
    # Separately implement Lean's sweep, including the subset pruning and fold.
    def full(depth,v,used):
        stats['full_calls'] += 1
        if depth == 0: return 1<<v
        mask=0
        for w in indices(rows[v]&~used):
            mask |= full(depth-1,w,used|1<<w)
        return mask
    def sweep(depth,v,used,active):
        stats['sweep_calls']+=1
        stats[kind+'_generic_calls']+=1
        if depth==0:return active&~(1<<v)
        if active&used==active:return active
        for w in indices(rows[v]&~used):
            if not active:break
            active=sweep(depth-1,w,used|1<<w,active)
        return active
    def packed(depth,v,used,active):
        stats['packed_calls']+=1
        stats[kind+'_packed_calls']+=1
        if depth==0: return active&~(1<<v)
        if depth==1: return active&~(rows[v]&~used)
        if active&used==active:return active
        if depth==2:
            mask=0
            for w in indices(rows[v]&~used):
                mask|=rows[w]&~(1<<w)
                stats['two_hop_row_visits']+=1
            return active&~(mask&~used)
        for w in indices(rows[v]&~used):
            if not active: break
            marked=used|1<<w
            if rows[w]&marked==rows[w]:
                stats['saturated_skips']+=1
                continue
            active=packed(depth-1,w,marked,active)
        return active
    pk=active
    mask=0; keep=active
    for d in (3,7,15):
        before=stats['sweep_calls']; mask|=full(d,start,1<<start)
        keep=sweep(d,start,1<<start,keep)
        pk=packed(d,start,1<<start,pk)
        assert pk==keep,(start,d,rows,active,pk,keep)
        stats[kind+"_packed_depth_comparisons"]+=1
        dfs_by_depth[d]+=stats['sweep_calls']-before
        assert keep==active&~mask,(start,d,rows,active,keep,mask)
        stats['depth_comparisons']+=1
    stats['sweep_queries']+=1
    return keep

def facts(rows,marks):
    degrees=tuple(r.bit_count() for r in rows)
    hazard=marks|sum(1<<i for i,x in enumerate(degrees) if x>=4)
    blocked=sum(1<<i for i,d in enumerate(degrees) if ((marks>>i&1) and d>=2) or (d>=3 and rows[i]&hazard))
    return degrees,hazard,blocked

def add(rows,u,v):
    a=list(rows);a[u]|=1<<v;a[v]|=1<<u;return tuple(a)

def visit(rows,marks,offset,depth):
    global maxlive,maxdepth
    assert depth<=128
    maxdepth=max(maxdepth,depth)
    dest,tag,params,after=decode(offset); stats[tag]+=1; stats['nodes']+=1
    stats['max_offset']=max(stats['max_offset'],after)
    if tag=='reference':
        slot,w=params; assert slot in cache, (offset,slot)
        prior,pm=cache[slot]
        if pm&marks==pm and all(a&b==a for a,b in zip(prior,rows)):
            stats['included']+=1
        else:
            image=tuple((w>>(5*i))&31 for i in range(N))
            assert max(image)<N and len(set(image))==N,(offset,image)
            assert all(marks>>image[i]&1 for i in indices(pm)),offset
            assert all(rows[image[i]]>>image[j]&1 for i in range(N) for j in indices(prior[i])),offset
            stats['embeddings']+=1
    else:
        degrees,hazard,blocked=facts(rows,marks)
        if tag=='three':assert marks.bit_count()>2,offset
        elif tag=='adjacent':
            u,v=params; assert u<N and v<N and marks>>u&1 and marks>>v&1 and rows[u]>>v&1,offset
        elif tag=='high':
            u,v=params; assert u<N and v<N and marks>>u&1 and rows[u]>>v&1 and degrees[v]>=4,offset
        elif tag=='branch':
            u,=params; assert u<N and not marks>>u&1 and degrees[u]<3,offset
            # fronts are empty and size=21; no fresh-vertex child.
            # quotaRejects is precisely blocked for a missing symmetric edge.
            if degrees[u]==2 and marks.bit_count()<2 and not rows[u]&hazard:
                after=visit(rows,marks|1<<u,after,depth+1)
            candidate=ALL&~((1<<u)|rows[u]|blocked)
            stats['branch_candidate_bits']+=candidate.bit_count()
            keep=endpoint_sweep(rows,u,candidate,"branch")
            stats['branch_survivor_bits']+=keep.bit_count()
            for v in indices(keep): after=visit(add(rows,u,v),marks,after,depth+1)
        else:
            u=params[0];assert u<N,offset
            # Existing edges are always retained. The remaining potential edges are exactly
            # the quota-admissible endpoints not closing a 4,8,16 cycle.
            candidate=ALL&~((1<<u)|rows[u]|blocked)
            upper=rows[u]|endpoint_sweep(rows,u,candidate,"capacity")
            minimum=3 if ((marks.bit_count()>=2 and not marks>>u&1) or rows[u]&hazard) else 2
            stats['capacity_queries']+=1
            if tag=='mark':
                assert upper.bit_count()<=2,offset
                after=visit(rows,marks|1<<u,after,depth+1)
            elif tag=='edge':
                v=params[1];assert v<N and upper.bit_count()<=minimum and upper>>v&1,offset
                after=visit(add(rows,u,v),marks,after,depth+1)
            elif tag=='short':assert upper.bit_count()<minimum,offset
            else:raise AssertionError(tag)
    if dest is not None:
        cache[dest]=(rows,marks);stats['cache_writes']+=1
        maxlive=max(maxlive,len(cache))
    return after

t0=time.perf_counter();root=tuple(((1<<(i-1)) if i>0 else 0)|((1<<(i+1)) if i+1<N else 0) for i in range(N))
last=visit(root,0,0,1)
result={'scope':'independent full-endpoint, generic sweep, and packed row sweep replay; not Lean or stock acceptance','source_sha256':sha256(raw).hexdigest(),'source_bytes':len(raw),'certificate_suffix_sha256':sha256(suffix.encode()).hexdigest(),'definitions':len(definitions),'final_offset':last,'max_depth':maxdepth,'maximum_cache_slots':maxlive,'stats':dict(stats),'dfs_calls_by_depth':dict(dfs_by_depth),'elapsed_seconds':round(time.perf_counter()-t0,3),'exit_status':0}
print(json.dumps(result,indent=2));
if len(sys.argv)>2:Path(sys.argv[2]).write_text(json.dumps(result,indent=2)+'\n')
