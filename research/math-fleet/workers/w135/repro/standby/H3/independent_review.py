"""Reconstruct actual W135 strict H3 row tables, clauses and ordered unit-propagation data."""
from pathlib import Path
from itertools import combinations
from functools import lru_cache
import re,json,hashlib,sys
candidate=Path(sys.argv[1]);output=Path(sys.argv[2])
s=candidate.read_text()
def arr(name):
    return [int(x,0) for x in re.search(r'^def '+name+r' : Array Nat := #\[([^\n]*)\]$',s,re.M)[1].split(',') if x]
def table(name,length):
    pat='^private def '+name+r'Block(\d+) \(q : Nat\).* := (.*)'
    blocks={int(idx):rhs for idx,rhs in re.findall(pat,s,re.M)}
    assert blocks and list(blocks)==list(range(len(blocks)))
    code=re.search(r'^def '+name+r'Read \(i : Nat\) : Nat :=\s+let q := i >>> (\d+)\s+let k := i &&& (\d+)\s+match (.*?) with',s,re.M)
    power=int(code[1]);g=1<<power;assert int(code[2])==g-1
    full=code[3]
    # The complete finite dispatch tree is evaluated at every block index.
    def parse(exp):
        toks=re.findall(r'if|q|<|then|else|[A-Za-z]+Block\d+|0x[0-9a-f]+|\d+|[(),]',exp)
        def expr(i):
            t=toks[i]
            if t=='(':
                a,i=expr(i+1)
                if toks[i]==',':
                    b,i=expr(i+1);assert toks[i]==')'; return (a,b),i+1
                assert toks[i]==')'; return a,i+1
            if t=='if':
                assert toks[i+1:i+3]==['q','<'] and toks[i+4]=='then'
                k=int(toks[i+3]);a,i=expr(i+5);assert toks[i]=='else';b,i=expr(i+1)
                return ('if',k,a,b),i
            if t.startswith(name+'Block'):
                assert toks[i+1]=='q';return ('block',int(t[len(name+'Block'):])),i+2
            assert t.startswith('0x');return int(t,16),i+1
        ast,end=expr(0);assert end==len(toks);return ast
    blockTrees={idx:parse(rhs) for idx,rhs in blocks.items()};top=parse(full)
    def lookup(tree,q):
        if tree[0]=='if':return lookup(tree[2] if q<tree[1] else tree[3],q)
        if tree[0]=='block':return lookup(blockTrees[tree[1]],q)
        return tree
    out=[]
    for i in range(length):
        q,k=divmod(i,g);tag,word=lookup(top,q)
        if tag<65536:shift=tag*k;width=tag
        else:
            off=tag-65536;stride=off%32;ix=off>>(5+stride*k);mask=(1<<stride)-1
            shift=ix&mask;width=((ix>>stride)&mask)-shift
        assert width>=0
        out.append((word>>shift)% (1<<width))
    return out
base,learnedCount=4097,4951
def make_rows(name,n,pair_count,fuel,depth,offset,pairbits):
    values=table(name,n);pairs=table(name+'Pair',pair_count)
    prefix=s.split('def '+name+'Prefix (bits : Nat) : Nat × Nat :=',1)[1].split('def '+name+'Tokens',1)[0]
    left,right=map(lambda a:int(a,16),re.findall(r'0x([0-9a-f]+)',prefix));rows=prefix.splitlines()
    w,pow_=map(int,re.search(r'>>> \((\d+) \* \(bits % (\d+)\)\)\) %',prefix).groups());size=1<<w; assert pow_==512 and ' (bits >>> 9) % 4' in prefix
    mod,sl,sr=map(int,re.search(r'\(\(code >>> 4\) \* (\d+) \+ rem % (\d+), rem >>> (\d+)\)',prefix).groups());assert mod==sl==1<<sr
    assert f'{name}Tokens {fuel} (' in s and f'{name}Expand {depth})' in s and f'if t < {offset} then t :: tail' in s
    assert f'{name}PairRead (k / 16) >>> ({2*pairbits} * (k % 16))' in s
    @lru_cache(maxsize=None)
    def expand(t,d):
        if t<offset:return (t,)
        assert d>0
        a,b=divmod(t-offset,16);packed=pairs[a]>>(2*pairbits*b);mask=(1<<pairbits)-1
        u,v=packed&mask,(packed>>pairbits)&mask;assert u<t and v<t
        return expand(u,d-1)+expand(v,d-1)
    def unpack(bits):
        decoded=[];used=0
        while bits>1:
            head=(left>>(w*(bits%512)))%(1<<w);code=head
            if head%16==0:
                j=(head>>4)*4+(bits>>9)%4;code=(right>>(w*j))%size
            count=code%16;assert count>0;rem=bits>>count
            t=(code>>4)*mod+rem%mod;bits=rem>>sr;used+=1;assert used<=fuel
            decoded.extend(expand(t,depth))
        assert bits==1
        return decoded
    return [unpack(b) for b in values]
width = int(re.search(r'previous \+ \(q <<< (\d+)\)',s)[1]);mask=(1<<width)-1
assert f'let remainder := (bits >>> (q+1)) &&& {mask}' in s and 'let q := Nat.log2 ((bits + 1) ^^^ bits)' in s
assert f'value :: gapLiterals n value (bits >>> (q+{width+1}))' in s and 'gapLiterals 28 0 (litRead i)' in s
rows=[]
for bits in table('lit',base+learnedCount):
    row=[];prev=0
    while bits>1:
        q=0
        while (bits>>q)&1:q+=1
        delta=(q<<width)+((bits>>(q+1))&mask)
        prev=(prev+delta)&2047;row.append(prev);bits>>=(q+1+width)
    assert bits==1 and len(row)<=28
    rows.append(row)
learned=make_rows('reason',learnedCount,399,56,7,9047,14)
assert len(rows)==base+len(learned) and not rows[-1]
physical=arr('physical')
def col(a,b,c):return 256*a+16*b+c
def aux(t,a,b):return 4096+256*t+16*a+b
def encode(c,b):return 2*c+int(b)
legal=set()
for a,b,c,d in combinations(range(16),4):
    seq=(col(a,b,c),col(a,b,d),col(a,c,d),col(b,c,d))
    for x,y,z in combinations(seq,3):
        for bit in (0,1):legal.add((encode(x,bit),encode(y,1-bit),encode(z,bit)))
for a,b,c,d,e in combinations(range(16),5):legal.add(tuple(encode(x,0) for x in (col(a,b,c),col(b,c,d),col(c,d,e))))
for a,b,c,d,e,f in combinations(range(16),6):legal.add(tuple(encode(x,1) for x in (col(a,b,c),col(b,c,d),col(c,d,e),col(d,e,f))))
for a,b in combinations(range(16),2):
    legal.add((encode(aux(3,a,b),0),encode(aux(2,a,b),0)));legal.add((encode(aux(1,a,b),0),encode(aux(4,a,b),0)))
    for x in range(a+1,b):legal.add((encode(col(a,x,b),0),encode(aux(1,a,b),1)))
    for x,y in combinations(range(a+1,b),2):
        for bit,tag in ((0,3),(1,2)):legal.add((encode(col(a,x,y),bit),encode(col(x,y,b),bit),encode(aux(tag,a,b),1)))
    for x,y,z in combinations(range(a+1,b),3):legal.add((encode(col(a,x,y),1),encode(col(x,y,z),1),encode(col(y,z,b),1),encode(aux(4,a,b),1)))
units=[(6, 7, 8, True), (7, 8, 9, False), (6, 7, 9, False), (6, 8, 9, False), (4, 5, 6, False), (3, 4, 5, True), (7, 9, 10, True), (11, 12, 13, False), (2, 4, 6, True)]
actually=[(int(a),int(b),int(c),str(z)=='true') for a,b,c,z in re.findall(r'\(\((\d+),(\d+),(\d+)\),(true|false)\)',re.search(r'^def units : .*$',s,re.M)[0])]
assert units==actually
for a,b,c,z in units:legal.add((encode(col(a,b,c),z),))
assert len(legal)==35753
for i,row in enumerate(rows[:base]):
    assert tuple(encode(physical[k//2],k%2) for k in row) in legal,(i,row)
for i,hints in enumerate(learned,base):
    false=set(rows[i])
    for jn,j in enumerate(hints):
        assert 0<=j<i
        assert all((lit^1) not in false for lit in rows[j])
        remain=[v for v in rows[j] if v not in false]
        if len(remain)==0:
            assert jn+1==len(hints)
            break
        assert len(remain)==1
        false.add(remain[0]^1)
    else:raise ValueError(('no conflict',i))
assert 'theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by' in s
report=dict(id='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R1.H1.R1.H3',file_bytes=candidate.stat().st_size,proof_sha256=hashlib.sha256(candidate.read_bytes()).hexdigest(),checker='independent_review.py',scope='Exact submitted arrays, supplied geometric signs, geometry clause membership and full positive-hint RUP proof',all_geometric_clauses=len(legal),used_geometric_clauses=base,learned_rows=len(learned),checked_hint_references=sum(len(x) for x in learned),ends_in_empty_clause=True)
output.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
