"""Regenerate a trimmed signotope proof's initial clauses from compact geometric rules.

The emitted data and list decoder can replace the initial segment of emit_signotope.py's
literal table without changing variable IDs, literal order, or the independently checked
geometric soundness adapter. This module invokes no solver.
"""
from itertools import combinations
from pathlib import Path
import argparse
import sys


def atoms():
    colors = [('c', *xs) for xs in combinations(range(16), 3)]
    aux = [('a', t, x, y) for t in range(1, 5) for x, y in combinations(range(16), 2)]
    return colors + aux


def physical(atom):
    tag, a, b, c = atom
    return (4096 if tag == 'a' else 0) + 256*a + 16*b + c


def expand(kind, points):
    def c(x,y,z,bit):
        return (('c',x,y,z), bit)
    def a(t,x,y,bit):
        return (('a',t,x,y), bit)
    p=points
    if kind < 8:
        q=list(combinations(p,3))
        row=list(combinations(q,3))[kind//2]
        bit=kind%2
        return [(('c',*r),bit if i!=1 else 1-bit) for i,r in enumerate(row)]
    if kind in (8,9):
        return [c(*p[i:i+3],kind-8) for i in range(len(p)-2)]
    if kind in (10,11):
        return [a(t,*p,0) for t in ((3,2) if kind==10 else (1,4))]
    if kind==12:
        return [c(*p,0),a(1,p[0],p[-1],1)]
    if kind in (13,14):
        return [c(*p[:3],kind-13),c(*p[1:4],kind-13),
                a(3 if kind==13 else 2,p[0],p[-1],1)]
    if kind==15:
        return [c(*p[i:i+3],1) for i in range(3)]+[a(4,p[0],p[-1],1)]
    if kind in (16,17):
        return [c(*p,kind-16)]
    raise ValueError(kind)


def rule_key(row):
    points=sorted({p for atom,_ in row for p in (atom[1:] if atom[0]=='c' else atom[2:])})
    if len(row)==1:
        kinds=(16,17)
    elif all(atom[0]=='c' for atom,_ in row):
        kinds=range(10)
    else:
        kinds=range(10,16)
    for kind in kinds:
        arity = 4 if kind<8 else (5,6,2,2,3,4,4,5,3,3)[kind-8]
        if len(points)==arity and expand(kind,points)==row:
            # Right-align the tag but preserve lexicographic order within fixed arity.
            packed=0
            for pt in points: packed=16*packed+pt
            return packed*32+kind
    raise ValueError(f'no geometric rule for {row}')


def encode_blocks(name, keys, block, lean_array):
    """Integer table with random-access records, using the minimum and width per block."""
    words,metas=[],[]
    for i in range(0,len(keys),block):
        rows=keys[i:i+block]
        lo=min(rows)
        width=(max(rows)-lo).bit_length()
        deltas=sum((k-lo)<<(width*j) for j,k in enumerate(rows))
        metas.append((lo<<5)|width)
        words.append(deltas)
        for j,k in enumerate(rows):
            assert (metas[-1]>>5)+((words[-1]>>(width*j))% (1<<width))==k
    # Keep kernel array literals short and the syntax tree shallow.
    def arr(label, values):
        if len(values)<=128:
            return lean_array(label,values)+f'def {label}At (i : Nat) := {label}.getD i 0\n'
        parts=[values[i:i+96] for i in range(0,len(values),96)]
        code=''.join(lean_array(label+str(i),p) for i,p in enumerate(parts))
        def get(lo,hi):
            if hi==lo+1:return label+str(lo)
            mid=(lo+hi)//2
            return f'(if i < {96*mid} then {get(lo,mid)} else {get(mid,hi)})'
        return code+f'def {label}At (i : Nat) := ({get(0,len(parts))}).getD (i % 96) 0\n'
    return (arr(name+'Meta',metas)+arr(name+'Low',words)+
        f'def {name} (i : Nat) :=\n  let h := {name}MetaAt (i / {block})\n  let w := h % 32\n  (h >>> 5) + ({name}LowAt (i / {block}) >>> (w * (i % {block}))) % (2^w)\n')


DECODER=r'''def geoLiteral (offset a b c s : Nat) : Nat :=
  let word := geoInverse.getD (offset + 16*a + b) 0
  2*((word >>> (GEO_BITS*c)) % GEO_MOD) + s

def geoInput (i : Nat) : List Nat :=
  let k := geoRule i
  let t := k % 32
  let v0 := (k >>> 5) % 16
  let v1 := (k >>> 9) % 16
  let v2 := (k >>> 13) % 16
  let v3 := (k >>> 17) % 16
  let v4 := (k >>> 21) % 16
  let v5 := (k >>> 25) % 16
  let c := geoLiteral 0
  let u := geoLiteral 256
  if t < 8 then
    let s := t % 2
    let j := t / 2
    let fst := if j = 3 then c v3 v2 v0 s else c v3 v2 v1 s
    let mid := if j < 2 then c v3 v2 v0 (1-s) else c v3 v1 v0 (1-s)
    let lst := if j = 0 then c v3 v1 v0 s else c v2 v1 v0 s
    [fst,mid,lst]
  else if t = 8 then [c v4 v3 v2 0,c v3 v2 v1 0,c v2 v1 v0 0]
  else if t = 9 then [c v5 v4 v3 1,c v4 v3 v2 1,c v3 v2 v1 1,c v2 v1 v0 1]
  else if t = 10 then [u 3 v1 v0 0,u 2 v1 v0 0]
  else if t = 11 then [u 1 v1 v0 0,u 4 v1 v0 0]
  else if t = 12 then [c v2 v1 v0 0,u 1 v2 v0 1]
  else if t = 13 then [c v3 v2 v1 0,c v2 v1 v0 0,u 3 v3 v0 1]
  else if t = 14 then [c v3 v2 v1 1,c v2 v1 v0 1,u 2 v3 v0 1]
  else if t = 15 then [c v4 v3 v2 1,c v3 v2 v1 1,c v2 v1 v0 1,u 4 v4 v0 1]
  else [c v2 v1 v0 (t-16)]
'''


from math import comb
from itertools import accumulate

ARITIES=(5,6,2,2,3,4,4,5,3,3)
SIZES=(8*comb(16,4),*(comb(16,k) for k in ARITIES))
ENDS=tuple(accumulate(SIZES))

def ordinal(key):
    """Lex index equals C(16,k)-1 minus the colex rank of reflected points."""
    t=key % 32
    k=4 if t<8 else ARITIES[t-8]
    points=[(key>>(5+4*j))%16 for j in reversed(range(k))]
    rank=comb(16,k)-1-sum(comb(15-x,k-i) for i,x in enumerate(points))
    return rank*8+t if t<8 else ENDS[t-8]+rank

def recover(code):
    part=next(i for i,v in enumerate(ENDS) if code<v)
    local=code-(ENDS[part-1] if part else 0)
    t=part+7 if part else local%8
    arity=ARITIES[part-1] if part else 4
    r=comb(16,arity)-1-(local if part else local//8)
    packed=0
    for j in reversed(range(1,arity+1)):
        c=0
        for step in (8,4,2,1):
            if comb(c+step,j)<=r:
                c+=step
        r-=comb(c,j)
        packed=16*packed+(15-c)
    assert r==0
    return packed*32+t

def ordinal_data(keys,array,encode_blocks):
    ods=[ordinal(k) for k in keys]
    assert all(recover(v)==k for v,k in zip(ods,keys))
    packed=min((encode_blocks('geoOrdinal',ods,b,array) for b in (8,16,24,32,48,64)),key=len)
    rows=[sum(comb(x,j)<<(14*x) for x in range(16)) for j in range(7)]
    out=packed+array('geoChooseTable',rows)+'''def geoChoose (w x : Nat) := (w >>> (14*x)) % 16384
def geoPoints : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, r =>
    let w := geoChooseTable.getD (j+1) 0
    let a := if geoChoose w 8 ≤ r then 8 else 0
    let b := if geoChoose w (a+4) ≤ r then a+4 else a
    let c := if geoChoose w (b+2) ≤ r then b+2 else b
    let d := if geoChoose w (c+1) ≤ r then c+1 else c
    ((15-d) <<< (4*j)) + geoPoints j (r-geoChoose w d)
def geoRule (i : Nat) : Nat :=
  let z := geoOrdinal i
'''
    for g,hi in enumerate(ENDS):
        k=4 if g==0 else ARITIES[g-1]
        t='z%8' if g==0 else str(g+7)
        r=f'{hi-1}-z' if g else f'{comb(16,k)-1}-z/8'
        if g<len(ENDS)-1:
            out+=f'  if z < {hi} then (geoPoints {k} ({r}) <<< 5) + {t}\n  else '
        else:
            out+=f'(geoPoints {k} ({r}) <<< 5) + {t}\n'
    return out.replace('else   if','else if')


def geometric_data(variables, inputs, lean_array, codec="fast"):
    var=atoms()
    lookup={var[v-1]:i for i,v in enumerate(variables)}
    bits=max(1,(len(variables)-1).bit_length())
    words=[0]*(max(physical(x) for x in lookup)//16+1)
    for atom,i in lookup.items():
        addr=physical(atom)
        words[addr//16] |= i<<(bits*(addr%16))
    keys=[]
    for row in inputs:
        encoded=[(var[variables[x//2]-1],x%2) for x in row]
        k=rule_key(encoded)
        t,vs=k%32,k>>5
        arity=4 if t<8 else (5,6,2,2,3,4,4,5,3,3)[t-8]
        points=[(vs>>(4*j))%16 for j in reversed(range(arity))]
        restored=[]
        for a,bit in expand(t,points):
            code=physical(a)
            dense=(words[code//16]>>(bits*(code%16))) % (1<<bits)
            restored.append(2*dense+bit)
        if restored!=row:
            raise AssertionError((k,restored,row))
        keys.append(k)
    if codec == "fast":
        packed = min((encode_blocks('geoRule', keys, b, lean_array) for b in
                      (4,8,12,16,24,32)),key=len)
    elif codec == "ordinal":
        packed = ordinal_data(keys, lean_array, encode_blocks)
    else:
        raise ValueError(f"unknown codec {codec}")
    return lean_array('geoInverse',words)+packed+DECODER.replace('GEO_BITS',str(bits)).replace('GEO_MOD',str(1<<bits))


def literal_table(variables, lits, initial, table, lean_array, codec="fast"):
    init=geometric_data(variables,lits[:initial],lean_array,codec)
    rest=min((table('lit',lits[initial:],a,b) for a,b in [(4,5),(5,5),(5,6),(6,6)]),key=len)
    return init+rest.replace('def litList (','def learnedList (')+f'def litList (i : Nat) := if i < {initial} then geoInput i else learnedList (i-{initial})\n'


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('current_source','cnf','lrat','output','snippet'):
        parser.add_argument(name,type=Path)
    parser.add_argument('--codec',choices=['fast','ordinal'],default='fast')
    args=parser.parse_args()
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from emit_signotope import read_proof, table, array
    v,lits,_,n=read_proof(args.cnf,args.lrat)
    new=literal_table(v,lits,n,table,array,args.codec)
    old=args.current_source.read_text()
    a=old.index('def lit0 :')
    b=min(old.index(s) for s in ('def reason0 :','def plan0 :') if s in old)
    src=old[:a]+new+old[b:]
    args.output.write_text(src)
    args.snippet.write_text(geometric_data(v,lits[:n],array,args.codec))
    print('geometric inputs',n,'old literal bytes',b-a,'new literal bytes',len(new),'file bytes',len(src.encode()),'savings',b-a-len(new))
