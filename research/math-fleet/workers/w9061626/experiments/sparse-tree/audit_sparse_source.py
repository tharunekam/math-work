"""Re-read every lookup and decode the exact bit stream in the complete inherited candidate."""
from collections import Counter
from itertools import combinations
from math import gcd,prod
from pathlib import Path
import hashlib,json,re,time
from replay_certs import OWNERS,candidates,constraint,validate_tables

root=Path(__file__).resolve().parent
src=next((root/'sparse-tree/proofs').glob('*.lean'))
text=src.read_text()
sha=lambda b:hashlib.sha256(b).hexdigest()
def unpack_dictionary(kind):
    match=re.search(r'def '+kind+r'Dictionary : Dictionary := ⟨([0-9,]+)#\[([^⟩]+)⟩',text)
    n,w,v,B,a,b,dw=map(int,match[1].rstrip(',').split(','))
    offsets,records=([int(x,16) for x in re.findall('0x[0-9a-f]+',s)]for s in match[2].split('],#['))
    def packed(xs,width,i):return (xs[i//16]>>(width*(i%16)))%(1<<width)
    result={}
    for i in range(n):
        word=packed(records,w,i);k=word>>v
        d=packed(offsets,dw,k*a%2305843009213693951%B)
        assert (d-n if d>=n else(k*b%2305843009213693951%n+d)%n)==i and k not in result
        result[k]=word%(1<<v)
    return result
norm=unpack_dictionary('normal');masks=unpack_dictionary('mask')
pool=[int(x,16)for x in re.findall('0x[0-9a-f]+',re.search(r'def maskPool : Array Nat := #\[(.*?)\]',text,re.S)[1])]
def parsed(name,stop):
    s=text.split('def '+name+' :',1)[1].split('def '+stop,1)[0];ret={}
    for l in s.splitlines():
        if m:=re.fullmatch(r'  \| (\d+), m => match m with',l):key=int(m[1])
        if m:=re.fullmatch(r'    \| (\d+) => (.+)',l):ret[key,int(m[1])]=m[2]
    return ret
ranks={k:(int(t),int(w,16))for k,pair in parsed('getRank','candidates').items()for t,w in [pair[1:-1].split(',')]}
shapes={k:list(map(int,word[1:-1].split(',')))for k,word in parsed('candidates','actualMask').items()}
multipliers={k:int(v)for k,v in parsed('multiplier','certifiedRankFields').items()}
def rank(p,m,r):
    t,word=ranks[p,m];v=(word>>(11*r))%2048
    return (t-v)%t if v<t else None
charges=Counter()
for (p,m),(T,word) in ranks.items():
    inv=multipliers[p,m];assert p*inv%m==1
    for r in range(m):
        e=rank(p,m,r);assert rank(p,m,inv*r%m)==(None if e is None else (e+1)%T)
        charges['rank_residues']+=1
for k,v in norm.items():
    p,m,b=k>>20,(k>>10)%1024,k%1024
    assert pow(multipliers[p,m],v%1024,m)*(v>>10)%m==b
for key,idx in masks.items():
    stage,n,p,m,r,mm,rr,delta=(key>>s & ((1<<w)-1)for s,w in ((59,4),(50,9),(45,5),(35,10),(25,10),(15,10),(5,10),(0,5)))
    bits=pool[idx];xs=shapes[stage,n];assert len(xs)==n and bits>>n==0
    for i,u in enumerate(xs):
        e=rank(p,m,r*u%m)
        if mm:
            other=rank(p,mm,rr*u%mm);g=gcd(ranks[p,m][0],ranks[p,mm][0]);bad=e is not None and other is not None and (e+delta-other)%g!=0
        else:bad=e is None
        assert ((bits>>i)&1)==bad
        charges['rejection_bits']+=1
# Parse the actual Lean decision tree. Its low-bit divisors must match its depth.
decision=re.search(r'def nextChoice .*? :=\s*([^\n]+)\n',text)[1].strip()
leaves={}
def walk_code(at,depth,prefix):
    m=re.match(r'\((\d+),c/(\d+)\)',decision[at:])
    if m:
        assert int(m[2])==1<<depth
        leaf=int(m[1]);assert leaf not in leaves;leaves[leaf]=(prefix,depth)
        return at+len(m[0])
    m=re.match(r'\(if c % (\d+) < (\d+) then ',decision[at:]);assert m and int(m[1])==2<<depth and int(m[2])==1<<depth
    j=walk_code(at+len(m[0]),depth+1,prefix);assert decision.startswith(' else ',j)
    j=walk_code(j+6,depth+1,prefix+(1<<depth));assert decision[j]==')'
    return j+1
assert walk_code(0,0,0)==len(decision)
class Stream:
    def __init__(self,c):self.c=c
    def __next__(self):
        items=[(e,w)for e,(p,w)in leaves.items() if self.c%2**w==p]
        assert len(items)==1
        e,w=items[0];self.c>>=w;charges['huffman_bits']+=w
        return e
# Calculate every surviving residue independently by direct powers for the published test factors.
from functools import cache
@cache
def orbit(p):
    xs=[1]
    while (nextval:=xs[-1]*p%47)!=1:xs.append(nextval)
    return xs
def pivot(state,index,allowed):
    p,x=state[-1-index]; ys=[y for _,y in state]
    gap=35-min(x-min(ys),max(ys)-x)
    pairs=[constraint(p,q,x-y)for q,y in state if q!=p];known=prod(g for g,_ in pairs);out=0
    for u in candidates(OWNERS[len(state):],gap):
        scalar=known*u;rs=[]
        for g,m,t,lookup in (test for _,test in pairs if test is not None):
            e=lookup[scalar//g%m]
            if e<0 or any((e-r)%gcd(t,T) for r,T in rs):break
            rs.append((e,t))
        else:
            pts=orbit(p)
            for e,pe in enumerate(pts):
                a=(pe*(scalar%47)-x)%47
                if allowed>>a&1 and all((e-r)%gcd(len(pts),T)==0 for r,T in rs):out|=1<<a
            if out==allowed:return out
    return out
def tree(state,allowed,stream):
    token=next(stream);assert 0<token<2**len(state)
    charges['nodes']+=1
    for j in range(len(state)):
        if token>>j&1:allowed=pivot(state,j,allowed);charges['pivots']+=1
    if allowed:
        charges['expanded']+=1;assert len(state)<5
        for offset in range(-35,36):
            if all(0<abs(offset-y)<36 for _,y in state):tree(state+((OWNERS[len(state)],offset),),allowed,stream)
start=time.monotonic();seen=set()
with (root/'rank-tables.txt').open()as f:validate_tables(f)
groups=re.findall(r'private theorem span(\d+)_(\d+)_(\d+) : span 36 23 \[11,13,5,7,17,19,29,31\] (\d+) (\d+) (\d+) :=\s+span_of \(c := (0x[0-9a-f]+)\)',text)
for i,lo,hi,ii,ll,hh,c in groups:
    assert(i,lo,hi)==(ii,ll,hh);i,lo,hi=map(int,(i,lo,hi));stream=Stream(int(c,16))
    for j in range(lo,hi):
        assert(i,j)not in seen;seen.add((i,j));seed=((2,0),(3,i-35))
        if all(0<abs(j-35-y)<36 for _,y in seed):
            charges['roots']+=1;tree(seed+((23,j-35),),2**47-1,stream)
    assert stream.c==0
assert seen=={(i,j)for i in range(25,35)for j in range(71)}
assert (len(groups),len(norm),len(masks),charges['rejection_bits'],charges['huffman_bits'],charges['nodes'],charges['pivots'],charges['expanded'])==(339,3214,3444,229280,310292,116589,134463,2589)
result={'source_sha256':sha(src.read_bytes()),'source_bytes':src.stat().st_size,'verifier_sha256':sha(Path(__file__).read_bytes()),'normalization_witnesses':len(norm),'mask_rows':len(masks),'distinct_addresses':len(norm)+len(masks),'intervals':len(groups),'offsets':len(seen),'seconds':round(time.monotonic()-start,3),**charges}
(root/'sparse-tree/literal-replay.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
