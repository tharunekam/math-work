"""Separately check every generated Lean certificate node and all three-offset hints."""
from ast import literal_eval
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from hashlib import sha256
from io import BytesIO
import json,re,tarfile

def non_ap(pts):
    s=set(pts)
    return all(2*b-a not in s for a,b in combinations(sorted(s),2))

def witnesses(seeds,marked,a,d):
    assert d>0 and a>=0 and a+16*d<102
    geom=[a+t*d for t in range(17)]
    return [j for j in geom if (j>=51 or j in seeds) and non_ap(marked+[j])]

counts=Counter()
solutions=[]
for path in sorted(Path('.').glob('HalfCase*.lean')):
    s=path.read_text()
    seed=literal_eval(re.search(r'private def seeds : List Nat := (\[.*\])',s)[1])
    history={}
    for key,prior,cmd in re.findall(r'private theorem (node\d+) : Denied seeds (\[[^\]]*\]) :=\n  ([^\n]+)',s):
        previous=literal_eval(prior)
        kind,word,rest,other=cmd.split(' ',3)
        assert word=='seeds' and literal_eval(rest)==previous
        assert len(previous)==len(set(previous)) and all(0<=x<102 for x in previous) and non_ap(previous)
        if kind=='pack':
            used=set(previous)
            geometries=literal_eval(other.split(' (by')[0])
            assert len(previous)+len(geometries)>7
            for a,d in geometries:
                possible=witnesses(seed,previous,a,d)
                assert not used.intersection(possible)
                used.update(possible)
            counts['pack']+=1
        else:
            assert kind=='split'
            av,dv,rest=other.split(' ',2)
            children=literal_eval(rest.split(' (by')[0])
            assert children==witnesses(seed,previous,int(av),int(dv))
            links=re.findall(r'\.cons (node\d+)',rest)
            assert len(links)==len(children)
            for j,link in zip(children,links,strict=True):assert history[link]==[j]+previous
            counts['split' if children else 'empty']+=1
        history[key]=previous
    root,rep,entry=re.search(r'theorem contradiction : Denied (\[.*?\]) (\[.*?\]) := (node\d+)',s).groups()
    assert literal_eval(root)==seed==literal_eval(rep)==history[entry]
    solutions.append(seed)

raw=Path('LowerClass.lean').read_text()
patterns=literal_eval(re.search(r'def patterns : List \(List Nat\) := (.*)',raw)[1])
assert patterns==solutions
hints=[literal_eval(s) for s in re.findall(r'def hints\d+ : Array Nat := #(.*)',raw)]
codes=Counter()
rows=[{a+t*d for t in range(17)} for d in range(1,4) for a in range(51-16*d)]
for x,y,z in product(range(17),repeat=3):
    ss=[x,17+y,34+z]
    color=set(ss)
    admitted=non_ap(ss) and all(r&color for r in rows)
    c=hints[x][17*y+z]
    if c==0:
        assert x<17+y and x+34+z==2*(17+y)
        codes['red_AP']+=1
    elif c==1:
        assert ss in patterns
        codes['resolved_sparse']+=1
    else:
        a=(c-39)%51;d=(c-39)//51+1
        assert 0<d and a+16*d<51 and all(a+t*d not in color for t in range(17))
        codes['empty_blue_row']+=1
    assert admitted==(c==1)

files=sorted([*Path('.').glob('HalfCase*.lean'),*Path('.').glob('ClassPart*.lean'),Path('LowerClass.lean'),Path('NoSparse.lean')],key=lambda k:k.name)
with tarfile.open('generated-lower102.tar.xz','w:xz') as tar:
    for path in files:
        data=path.read_bytes();info=tarfile.TarInfo(path.name);info.size=len(data);info.mtime=0
        tar.addfile(info,BytesIO(data))
artifact=Path('generated-lower102.tar.xz').read_bytes()
receipt={'method':'Independent parser checks emitted Lean split and packing proof arguments plus every sparse classification hint. Machine-kernel compilation is tracked separately.',
         'nodes':dict(counts),'classification':dict(codes),'rows_in_left_half':len(rows),'patterns':len(solutions),'members':len(files),
         'archive_bytes':len(artifact),'archive_sha256':sha256(artifact).hexdigest(),
         'sources':{p.name:sha256(p.read_bytes()).hexdigest() for p in files}}
Path('native-physical-sources.json').write_text(json.dumps(receipt,indent=2)+'\n')
print({k:v for k,v in receipt.items() if k!='sources'})
