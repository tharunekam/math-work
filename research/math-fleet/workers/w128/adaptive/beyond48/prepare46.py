"""Generate a complete, sharded pure-kernel Lean replay from the 96 checked cubes."""
import argparse
import gzip
import io
import json
from pathlib import Path
import sys
import zipfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from bench import prepare

ROWS=prepare(45,'verified32')
POSITIONS=[7,18,30,39,11]
PARENT='FourTermInterval.AffineCover.Classification46'
SETTINGS='set_option maxHeartbeats 0\nset_option maxRecDepth 32768'
TINY=5
PER_FILE=7

def xyz(xs):
    return '['+','.join(map(str,xs))+']'

def prefix(num):
    bits=[(0,0)] if num<32 else [(0,1),(1,int(num>=64))]
    return bits+[(i,num>>j&1) for j,i in enumerate(POSITIONS)]

def show_tree(t):
    if t[0]=='s':return f'(.split {t[1]} {show_tree(t[2])} {show_tree(t[3])})'
    den,weights=(0,[(t[1],1)]) if t[0]=='c' else (t[1],t[2])
    rows=[]
    for ix,price in weights:
        _,w,q,a,d=ROWS[ix];rows.append(f'⟨{a},{d},{w},{w-q},{price}⟩')
    return f"(.dual {den} [{', '.join(rows)}])"

def classify(t):
    if t[0]=='s':
        a,ca=classify(t[2]);b,cb=classify(t[3])
        return a+b,ca+cb
    return 1,int(t[0]=='e')

def namespace(part):return PARENT+'.'+part

def source(imports,ns,body):
    return '\n\n'.join(['\n'.join('import '+x for x in imports),'namespace '+ns,
                          SETTINGS,*body,'end '+ns])+'\n'

def generate(num,obj,write):
    tag=f'R46Cube{num:02d}'
    fixed=prefix(num)
    assert obj['fixed']==[list(x) for x in fixed]
    Y=[x for x,v in reversed(fixed) if v]; N=[x for x,v in reversed(fixed) if not v]
    groups=[];joins=[]
    def walk(t,yes,no):
        leaves,exceptions=classify(t)
        prop=f'Branch {xyz(yes)} {xyz(no)}'
        if t[0]=='e' or leaves<=TINY and not exceptions:
            j=len(groups);key=f'check{j}'
            if t[0]=='e':statement=f'theorem {key} : {prop} := exception{t[1]} (by decide +kernel)'
            else:
                statement=(f'private def cert{j} : Certificate := {show_tree(t)}\n\n'
                           f'theorem {key} : {prop} := checkedLeaf cert{j} (by decide +kernel)')
            groups.append(statement)
            return key,1
        i=t[1]
        on,l=walk(t[2],[i,*yes],no);off,r=walk(t[3],yes,[i,*no])
        term=f'(split {i} {on} {off})'
        if l+r<18:return term,l+r
        j=len(joins);name=f'join{j}';joins.append(f'private theorem {name} : {prop} := {term}')
        return name,1
    answer,_=walk(obj['tree'],Y,N);parts=[]
    for i in range(0,len(groups),PER_FILE):
        part=f'{tag}P{i//PER_FILE:03d}';parts.append(part)
        write(part,source(['ReplayBase46'],namespace(tag),groups[i:i+PER_FILE]))
    write(tag,source(parts,namespace(tag),joins+[f'theorem checked : Branch {xyz(Y)} {xyz(N)} := {answer}']))
    return parts

def overall():
    def inner(first,j,k):
        if j==len(POSITIONS):return f'R46Cube{first+k:02d}.checked'
        return f'(split {POSITIONS[j]} {inner(first,j+1,k|(1<<j))} {inner(first,j+1,k)})'
    head=f'(split 0 (split 1 {inner(64,0,0)} {inner(32,0,0)}) {inner(0,0,0)})'
    return source([f'R46Cube{i:02d}' for i in range(96)],PARENT,
        [f'theorem allCases : Branch [] [] := {head}',
         'theorem unconditional46 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 46 := upper46 allCases free',
         '#print axioms unconditional46'])

def cubedata(num,archive):
    name=f'cube-{num:02d}.json.gz'
    if archive:
        with zipfile.ZipFile(archive) as z:data=z.read(name)
    else:data=(HERE/'cubes'/name).read_bytes()
    return json.loads(gzip.decompress(data))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('destination',type=Path)
    p.add_argument('--archive',type=Path);p.add_argument('--first',type=int,default=0)
    p.add_argument('--last',type=int,default=96);args=p.parse_args()
    args.destination.mkdir(parents=True,exist_ok=True)
    write=lambda n,body:(args.destination/(n+'.lean')).write_text(body)
    for n in range(args.first,args.last):generate(n,cubedata(n,args.archive),write)
    write('VerifiedUpper46',overall())
