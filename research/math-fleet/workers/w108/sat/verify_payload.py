"""Independently decode and replay the packed tables in the generated Lean file."""
import json
import re
from pathlib import Path
import sys
from itertools import combinations
from math import comb
base=Path(sys.argv[1]);proof=Path(sys.argv[2]);text=proof.read_text()
def unpack_table(name):
    data=re.search(r'private def '+name+r' : T8 := (.+)',text)[1]
    tokens=iter(re.findall(r'\(|\)|[a-zA-Z]+|0x[0-9a-f]+|[0-9]+',data))
    def parse(token):
        if token=='z':return None
        assert token=='('
        t=next(tokens)
        if t=='l':v=[int(next(tokens),0)for _ in range(8)]
        else:
            assert t=='n'
            v=[parse(next(tokens))for _ in range(8)]
        assert next(tokens)==')'
        return v
    tree=parse(next(tokens));assert next(tokens,None)is None
    def get(i,shift):
        b=tree
        while shift>0 and b is not None:
            b=b[(i>>shift)&7];shift-=3
        return 0 if b is None else b[i&7]
    return get
def iv(a,b,c):return 1+comb(c,3)+comb(b,2)+a
def decode_rule(w):
    tag=w>>24; p=[(w>>i)&15 for i in (20,16,12,8,4,0)]
    a,b,c,d,e,f=p
    if tag<8:
        v=[iv(*x)for x in combinations(p[:4],3)];sel=list(combinations(v,3))[tag//2];return [x*s for x,s in zip(sel,(-1,1,-1)if tag%2==0 else(1,-1,1))]
    if tag==8:return [-iv(a,b,c),-iv(b,c,d),-iv(c,d,e)]
    if tag==9:return [iv(a,b,c),iv(b,c,d),iv(c,d,e),iv(d,e,f)]
    if tag==10:return [iv(a,e,f),iv(e,f,b),-iv(a,c,d),-iv(c,d,b)]
    if tag==11:return [iv(a,d,e),iv(d,e,f),iv(e,f,b),-iv(a,c,b)]
    return [[84],[112],[-119],[-120],[-35],[-220],[-77]][tag-12]
def vals(w,b):
    while w:
        yield w&((1<<b)-1);w>>=b
def clause_masks(lits):
    pp=nn=0
    for l in lits:
        if l>0: pp|=1<<(l-1)
        else:nn|=1<<(-l-1)
    return pp,nn
o=unpack_table('originalTable');l=unpack_table('learnedTable');h=unpack_table('hintTable')
orig=[json.loads(z)for z in (base/'original_core.jsonl').read_text().splitlines()]
lookup=[]
for i,r in enumerate(orig):
    got=decode_rule(o(i,9));assert sorted(got)==sorted(r['lits']),(i,got,r['lits']);lookup.append(clause_masks(got))
n=len(orig); total=0
for i,row in enumerate((base/'trim.lrat').read_text().splitlines()):
    split=[int(v) for v in row.split()];end=split.index(0)
    lits=[(t>>1)*(1 if t&1 else -1)for t in vals(l(i,9),11)];assert lits==split[1:end]
    cp,cn=clause_masks(lits); pbits,nbits=cn,cp
    hints=list(vals(h(i,9),14));total+=len(hints)
    for ht in hints:
        assert 1<=ht<=len(lookup)
        xp,xn=lookup[ht-1];rp=xp&~nbits;rn=xn&~pbits
        if rp==rn==0:break
        if rn==0 and rp.bit_count()==1:pbits|=rp
        if rp==0 and rn.bit_count()==1:nbits|=rn
    else: raise AssertionError(('propagation ended without conflict',i))
    lookup.append((cp,cn))
assert lookup[-1]==(0,0)
print(json.dumps({'source':proof.name,'original_rules_verified':n,'learned_rows_verified':len(lookup)-n,'hints':total,'last_clause':'empty'}))
