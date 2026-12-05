"""Pack ordered resolution reasons in a two-level Huffman code and an acyclic pair dictionary."""
from collections import Counter
from hashlib import sha256
from heapq import heapify,heappush,heappop
from pathlib import Path
import gzip,json,sys
from render import HERE,CERT,table,packed
from source_descriptors import encode
from central_search import formula,SPLIT
sys.path.insert(0,str(CERT/'opt-upstream'))
from lex import build
sys.path.insert(0,str(HERE.parents[1]/'signotope/cert'))
from pack import compress,reorder


def trace(mode):
    _,_,geom,_=formula(SPLIT,int(mode[1]))
    raw,_=build(mode)
    src=[tuple(map(int,l.split()[:-1])) for l in raw.splitlines()[1:]]
    db={i:c for i,c in enumerate(src,1)};inputs=set();learned=[]
    f=CERT/'opt-upstream'/(mode+'-optimized.lrat.gz')
    with gzip.open(f,'rb') as file:
        for line in file:
            a=list(map(int,line.split()));p=a.index(0,1);i=a[0];c=tuple(a[1:p]);h=tuple(a[p+1:-1]);db[i]=c;learned.append((i,h))
            inputs.update(j for j in h if j<=len(src))
    orig=sorted((i for i in inputs if i<=len(geom)),key=lambda j:encode(geom[j-1][0]))
    extra=sorted(i for i in inputs if i>len(geom))
    order=orig+extra+[i for i,h in learned]
    index={i:j for j,i in enumerate(order)}
    rows=[[2*(abs(v)-1)+int(v>0) for v in db[i]] for i in order]
    n=len(orig)+len(extra)
    hs=[[index[j] for j in h] for i,h in learned]
    ordered=[reorder(rows[n+k],h,rows,n+k) for k,h in enumerate(hs)]
    # Resolvents are checked using only row IDs and previously derived clauses.
    for k,h in enumerate(ordered):
        clause=set(rows[h[-1]])
        for j in reversed(h[:-1]):
            v={x for x in rows[j] if x^1 in clause}
            if len(v)!=1:raise ValueError(('opposite pivot',n+k,j,len(v)))
            x=v.pop();clause=(clause|set(rows[j]))-{x,x^1}
        if clause!=set(rows[n+k]):raise ValueError(('clause mismatch',n+k))
    return rows,n,len(orig),ordered


def huffman(freq):
    hp=[(n,x,[x]) for x,n in freq.items()]
    heapify(hp);new=max(freq)+1;length={x:0 for x in freq}
    if len(hp)==1:return {hp[0][1]:(0,1)}
    while len(hp)>1:
        n,_,a=heappop(hp);m,_,b=heappop(hp)
        for x in a+b:length[x]+=1
        heappush(hp,(n+m,new,a+b));new+=1
    ans={};last=0;code=0
    for x,k in sorted(length.items(),key=lambda kv:(kv[1],kv[0])):
        code<<=k-last;last=k
        ans[x]=(int(format(code,f'0{k}b')[::-1],2),k);code+=1
    return ans


def lookup(codes,root):
    first=[None]*(1<<root);branches={}
    for x,(v,n) in codes.items():
        if n<=root:
            for k in range(v,1<<root,1<<n):
                if first[k] is not None:raise ValueError('overlap')
                first[k]=(x<<5)+n
        else:
            k=v%len(first)
            branches.setdefault(k,[]).append((x,v>>root,n-root))
    second=[]
    for k,items in sorted(branches.items()):
        w=max(n for _,_,n in items)
        if first[k] is not None:raise ValueError('prefix overlap')
        first[k]=((len(second)<<5)+w)<<5
        page=[None]*(1<<w)
        for x,v,n in items:
            for j in range(v,1<<w,1<<n):
                if page[j] is not None:raise ValueError('overlap')
                page[j]=(x<<5)+n+root
        assert all(v is not None for v in page);second+=page
    assert all(v is not None for v in first)
    return first,second


def arr(name,values,w):
    xs=[sum(v<<(w*j) for j,v in enumerate(values[k:k+32])) for k in range(0,len(values),32)] or [0]
    return table(name,xs)


def code_stream(streams,first,rules,depth,low,root):
    freq=Counter(x>>low for r in streams for x in r)
    codes=huffman(freq);a,b=lookup(codes,root)
    wordbits=max(a+b).bit_length()
    head=arr('symbolA',a,wordbits)+arr('symbolB',b,wordbits)
    def read(x):
        v=a[x%len(a)]
        if v%32==0:
            offset=v>>10;w=(v>>5)%32
            v=b[offset+((x>>root)%2**w)]
        return v>>5,v%32
    words=[]
    for row in streams:
        bits=1
        for x in reversed(row):
            v,k=codes[x>>low];bits=(bits<<(low+k))+((x%2**low)<<k)+v
        z=bits
        for x in row:
            hi,k=read(z);assert hi*(1<<low)+(z>>k)%2**low==x
            z>>=low+k
        assert z==1;words.append(bits)
    rw=max(max(p) for p in rules).bit_length()
    chunks=[sum((a+(b<<rw))<<(2*rw*j) for j,(a,b) in enumerate(rules[t:t+16])) for t in range(0,len(rules),16)]
    dic=table('grammarPair',chunks)
    decode=f'''
def symbol (src : Nat → Nat) (j : Nat) := (src (j >>> 5) >>> ({wordbits}*(j &&& 31))) &&& {(1<<wordbits)-1}
def decodeTokens : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, bits =>
    if bits ≤ 1 then [] else
    let h := symbol symbolARead (bits &&& {(1<<root)-1})
    let v := if h % 32 > 0 then h else
      let offset := h >>> 10
      let w := (h >>> 5) &&& 31
      symbol symbolBRead (offset+((bits >>> {root}) % (1 <<< w)))
    let width := v % 32
    let tail := bits >>> width
    (((v >>> 5) <<< {low})+(tail &&& {(1<<low)-1})) :: decodeTokens n (tail >>> {low})
def expand : Nat → Nat → List Nat → List Nat
  | 0, t, tail => t :: tail
  | n+1, t, tail =>
    if t < {first} then t :: tail else
    let ix := t-{first}
    let pair := grammarPairRead (ix >>> 4) >>> ({2*rw}*(ix &&& 15))
    expand n (pair &&& {(1<<rw)-1}) (expand n ((pair >>> {rw}) &&& {(1<<rw)-1}) tail)
def reasonLocal (i : Nat) := (decodeTokens {max(map(len,streams))} (reasonRead i)).foldr (expand {depth}) []
'''
    reason=table('reason',words)
    out=head+dic+reason+decode
    return out,dict(low=low,root=root,word_bits=wordbits,dictionary= len(dic.encode()),
                    huffman_lookup=len(head.encode()),rows=len(reason.encode()),decoder=len(decode.encode()),
                    bytes=len(out.encode()),rules=len(rules),depth=depth)


def main(mode):
    rows,n,ng,hs=trace(mode);streams,first,rules,depth=compress(hs)
    best=None;results=[]
    for low in (4,5,6,7,8,9):
        for root in (7,9):
            source,stats=code_stream(streams,first,rules,depth,low,root);results.append(stats)
            if best is None or stats['bytes']<best[0]:
                best=(stats['bytes'],source,stats)
    _,source,stats=best;path=HERE/f'{mode}-ordered-reasons.lean'
    out='import Init\nnamespace W386Reasons\n'+source+'end W386Reasons\n';path.write_text(out)
    result=dict(mode=mode,learned=len(hs),inputs=n,geometric=ng,hints=sum(map(len,hs)),
                exact_binary_resolvents=len(hs),source_sha256=sha256(path.read_bytes()).hexdigest(),
                complete_source_bytes=path.stat().st_size,selected=stats,options=results)
    (HERE/f'{mode}-ordered-reasons.json').write_text(json.dumps(result,indent=2)+'\n')
    print(mode,result['complete_source_bytes'],stats,flush=True)
if __name__=='__main__':main(sys.argv[1])
