"""Render bounded Lean-kernel subtrees and join them into one complete geometric coloring proof."""
import argparse
import hashlib
import json
import re
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('units',type=Path);p.add_argument('trace',type=Path);p.add_argument('name')
p.add_argument('--nodes',type=int,default=128);p.add_argument('--per-file',type=int,default=16)
p.add_argument('--fast',action='store_true')
p.add_argument('--indexed',action='store_true',help='Give each subtree its own replay cursor to avoid repeating reductions')
p.add_argument('--sparse',action='store_true',help='Replay only the still-uncolored cells of a chosen progression')
p.add_argument('--output-dir',type=Path)
p.add_argument('--dag',action='store_true',help='Group independent node proofs by dependency height')
args=p.parse_args();d=args.output_dir or Path(__file__).resolve().parent
d.mkdir(exist_ok=True,parents=True)
if args.sparse:assert args.fast and args.indexed and args.nodes<4096
elif args.indexed:assert args.fast and args.nodes<256
check_name='Sparse.check24' if args.sparse else ('Indexed.check' if args.indexed else 'check')
width=24 if args.sparse else (20 if args.indexed else 12)
assert args.name.isalnum() and args.name[0].isalpha()
units=[tuple(map(int,line.split())) for line in args.units.read_text().splitlines()]
red=tuple(i for i,b in units if b>0); bm=sum(1<<i for i,b in units if b<0)
rm=sum(1<<i for i in red)
raw=args.trace.read_bytes();codes=[raw[i]+256*raw[i+1] for i in range(0,len(raw),2)]
windows=[(a,delta,tuple(range(a,a+15*delta,delta))) for delta in range(1,16) for a in range(218-14*delta)]
assert len(raw)==len(codes)*2
pair=[[0]*218 for _ in range(218)]
for x in range(218):
    for y in range(x):
        pts={2*x-y,2*y-x}
        if (x+y)%2==0:pts.add((x+y)//2)
        pair[x][y]=pair[y][x]=sum(1<<z for z in pts if 0<=z)
def newb(x,red,blue):
    for y in red:blue|=pair[x][y]
    return blue
blue=bm
for i,x in enumerate(red):blue=newb(x,red[:i],blue)
ends=[0]*len(codes);heights=[0]*len(codes)
def size(i,r,b):
    j=i+1;h=0
    for x in windows[codes[i]][2]:
        if b>>x&1:continue
        j0=j;j=size(j,(x,)+r,newb(x,r,b));h=max(h,heights[j0])
        b|=1<<x
    ends[i]=j;heights[i]=h+1
    return j
assert size(0,red,blue)==len(codes)

def listlit(xs):return '['+','.join(map(str,xs))+']'
def word(i):
    a,k,_=windows[codes[i]]
    return a+256*(k-1)+((ends[i]-i)<<12 if args.indexed else 0)
sources=[];blocks=0;ns='OMA.W315FirstRed.Window.'+('Fast.' if args.fast else '')+args.name
def board_literal(r,b):
    if not args.fast:return f'({listlit(r)}, {hex(b)})'
    values=[b&((1<<218)-1),sum(1<<(217-y) for y in r),sum(1<<(2*y) for y in r),
        sum(1<<(y//2) for y in r if y%2==0),sum(1<<(y//2) for y in r if y%2)]
    return '⟨'+','.join(map(hex,values))+'⟩'
def emit(i,r,b):
    global blocks
    name='node'+str(i)
    if ends[i]-i<=args.nodes:
        tape=0
        for pos in reversed(range(i,ends[i])):tape=(tape<<width)|word(pos)
        body=f'{check_name} {heights[i]} 0x{tape:x} (by decide +kernel)'
        blocks+=1
    else:
        j=i+1;prior=b;cuts=[]
        for x in windows[codes[i]][2]:
            if prior>>x&1:continue
            cuts.append((x,emit(j,(x,)+r,newb(x,r,prior))));j=ends[j];prior|=1<<x
        assert j==ends[i] and cuts
        terminal=word(i)&4095
        body=f'({check_name} 1 {terminal} (by decide +kernel))'
        for x,child in reversed(cuts):body=f'(branch {x} (by decide) {child} {body})'
    sources.append(f'theorem {name} : Dead {board_literal(r,b)} :=\n  {body}\n')
    return name
name=emit(0,red,blue);assert name=='node0'
files=[]; dependencies={}
base='SparseWindow' if args.sparse else ('IndexedWindow' if args.indexed else ('FastWindowProof' if args.fast else 'WindowProof'))
header=lambda imports: 'prelude\n'+''.join('import '+m+'\n' for m in imports)+f'namespace {ns}\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n'
final=f'\ntheorem closed : OMA.W315FirstRed.ClosedState 218 ({hex(rm)},{hex(bm)}) :=\n  close _ _ {listlit(red)} (by decide +kernel) node0\n#print axioms closed\n'
if args.dag:
    levels={}; slabs={}; imported={}
    for term in sources:
        match=re.match(r'theorem (node[0-9]+) :',term);assert match
        n=match[1];deps=re.findall(r'\bnode[0-9]+\b',term[match.end():]);assert all(v in levels for v in deps)
        level=max((levels[v] for v in deps),default=-1)+1;levels[n]=level
        slabs.setdefault(level,[]).append((n,deps,term))
    for level,rows in sorted(slabs.items()):
        for i in range(0,len(rows),args.per_file):
            group=rows[i:i+args.per_file];module=f'{args.name}L{level:02}S{i//args.per_file:03}'
            deps=sorted({imported[v] for _,ds,_ in group for v in ds});dependencies[module]=deps
            text=header(deps or [base])+'\n'.join(t for _,_,t in group)+'end '+ns+'\n'
            (d/(module+'.lean')).write_text(text);files.append(module)
            for n,_,_ in group:imported[n]=module
    file=args.name+'Closed';deps=[imported['node0']];dependencies[file]=deps
    (d/(file+'.lean')).write_text(header(deps)+final+'end '+ns+'\n');files.append(file)
else:
    for i in range(0,len(sources),args.per_file):
        file=args.name+'W'+str(i//args.per_file).zfill(4)
        imports=[files[-1]] if files else [base]
        body=header(imports)+'\n'.join(sources[i:i+args.per_file])
        if i+args.per_file>=len(sources):body+=final
        (d/(file+'.lean')).write_text(body+'end '+ns+'\n');files.append(file)
out={'source_sha256':hashlib.sha256(raw).hexdigest(),'positions':len(codes),'subtree_depth':heights[0],
     'complete_declarations':len(sources),'packed_subtrees':blocks,'modules':files,
     'nodes_per_ground_check':args.nodes,'indexed_subtree_addresses':args.indexed,'sparse_unknown_sites':args.sparse,'kernel_target':ns+'.closed'}
if args.dag:out['dependencies']=dependencies
(d/(args.name+'W.json')).write_text(json.dumps(out,indent=2)+'\n')
print(out['positions'],len(sources),blocks,len(files),out['kernel_target'],flush=True)
