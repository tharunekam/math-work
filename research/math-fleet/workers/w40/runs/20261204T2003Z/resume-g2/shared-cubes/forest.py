"""Complete each unclosed probe certificate by restricting its verified original binary tree and probing each remaining subcube."""
import argparse,hashlib,json,lzma,subprocess,sys,time
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for n in ['cnf','original_seeds','original_trees','closed_root','solver','out']:p.add_argument(n,type=Path)
a=p.parse_args();out=a.out.resolve();out.mkdir(exist_ok=True,parents=True)
def digest(data):return hashlib.sha256(data).hexdigest()
def parse(it):
    x=next(it)
    return (x,parse(it),parse(it)) if x else None
trees=[];seeds=[]
for claim,line in zip(a.original_seeds.read_text().splitlines(),a.original_trees.read_text().splitlines(),strict=True):
    s=claim.split();t=line.split();assert s[:2]==t[:2];it=iter(map(int,t[4:]));trees.append(parse(it));assert next(it,None) is None;seeds.append(set(map(int,s[2:])))
root_bytes=lzma.decompress(a.closed_root.read_bytes());previous=json.loads(root_bytes);assert len(previous)==1550 and len(trees)==1899
root=[i for i in range(len(trees)) if 'P'+str(i) not in previous]
future={f'P{i}':(trees[i],seeds[i]) for i in root};layers=[];decisions={};opposite=[];terminals={};started=time.monotonic()
while future:
    pending={};todo=out/f'level-{len(layers)}';todo.mkdir(exist_ok=True)
    for key,(tree,given) in future.items():
        assert tree is not None,key
        pivot,yes,no=tree;decisions[key]=pivot
        for tag,lit,nxt in [('a',pivot,yes),('b',-pivot,no)]:
            child=key+tag
            if -lit in given:opposite.append(child);continue
            pending[child]=(nxt,given|{lit})
    seedsfile=todo/'inputs.txt';seedsfile.write_text(''.join(k+' '+' '.join(map(str,sorted(s)))+'\n' for k,(_,s) in pending.items()))
    trace=todo/'cells.log';cmd=[str(a.solver.resolve()),str(a.cnf.resolve()),str(seedsfile),str(trace),'3']
    subprocess.run(cmd,check=True);subprocess.run([sys.executable,str(Path(__file__).with_name('trim_probes.py')),str(a.cnf.resolve()),str(trace),str(todo)],check=True)
    current=json.loads(lzma.decompress((todo/'proofs.json.xz').read_bytes()))
    future={k:v for k,v in pending.items() if k not in current}
    for k,ops in current.items():assert k not in terminals;terminals[k]=ops
    layers.append(dict(level=len(layers)+1,requested=len(pending),closed=len(current),remaining=len(future)))
    print(layers[-1],flush=True)
assert len(root)==349 and len(terminals)+len(opposite)==len(root)+len(decisions)
def store(n,x):
    raw=json.dumps(x,separators=(',',':')).encode();file=out/(n+'.json.xz');file.write_bytes(lzma.compress(raw,preset=7))
    return {'source_sha256':digest(raw),'archive_sha256':digest(file.read_bytes()),'bytes':file.stat().st_size}
report={'roots':len(trees),'root_probes':len(previous),'branched_roots':len(root),'decisions':len(decisions),'opposite_terminals':len(opposite),'terminal_probes':len(terminals),
        'all_termini':len(previous)+len(opposite)+len(terminals),'layers':layers,'seconds':round(time.monotonic()-started,3),
        'input_sha256':{k.name:digest(k.read_bytes()) for k in [a.cnf,a.original_seeds,a.original_trees,a.closed_root]},
        'proofs':store('terminals',terminals),'branches':store('branches',dict(decisions=decisions,opposites=opposite))}
(out/'forest.json').write_text(json.dumps(report,indent=2)+'\n')
