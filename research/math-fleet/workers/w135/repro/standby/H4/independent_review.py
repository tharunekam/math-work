"""Decode the exact submitted Lean numerals, validate the geometry, replay its own RUP rows."""
from pathlib import Path
from itertools import combinations
import re,json,hashlib
import sys
candidate=Path(sys.argv[1]); output=Path(sys.argv[2])
s=candidate.read_text()
def arr(name):
    return [int(x,0) for x in re.search(r'^def '+name+r' : Array Nat := #\[([^\n]*)\]$',s,re.M)[1].split(',') if x]
def readTable(name,length):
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
def table(name):return readTable(name,{'lit': 6640, 'reason': 3188, 'pair': 305}[name])
def unroll(v,width,fuel):
    result=[]
    while v>1 and fuel>0:
        result.append(v % (1<<width));v >>= width;fuel-=1
    assert v==1
    return result
lw,maxcl=map(int,re.search(r'def db \(i : Nat\) := unroll (\d+) (\d+)',s).groups())
hw,maxseq,base,depth=map(int,re.search(r'def hints \(i : Nat\) := \(unroll (\d+) (\d+) \(reasonRead \(i - (\d+)\)\)\)\.foldr \(expand (\d+)\)',s).groups())
offset=int(re.search(r'if t < (\d+) then t :: tail',s)[1]); pairs=table('pair')
rows=[unroll(x,lw,maxcl) for x in table('lit')]
def expand(tok,dep):
    if tok<offset:return [tok]
    assert dep>0
    j=tok-offset
    w=pairs[j//16] >> (2*hw*(j%16));lo=w% (1<<hw);hi=(w>>hw)%(1<<hw)
    assert lo<tok and hi<tok
    return expand(lo,dep-1)+expand(hi,dep-1)
learned=[sum((expand(t,depth) for t in unroll(x,hw,maxseq)),[]) for x in table('reason')]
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
units=[(6, 7, 8, True), (7, 8, 9, False), (6, 7, 9, False), (6, 8, 9, False), (4, 5, 6, False), (3, 4, 5, True), (7, 9, 10, True), (11, 12, 13, False), (2, 4, 6, False)]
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
assert 'theorem OMA.solution : OMA.' in s
report=dict(id='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R1.H1.R1.H4',file_bytes=candidate.stat().st_size,proof_sha256=hashlib.sha256(candidate.read_bytes()).hexdigest(),checker='independent_review.py',scope='Exact submitted arrays, supplied geometric signs, geometry clause membership and full positive-hint RUP proof',all_geometric_clauses=len(legal),used_geometric_clauses=base,learned_rows=len(learned),checked_hint_references=sum(len(x) for x in learned),ends_in_empty_clause=True)
output.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
