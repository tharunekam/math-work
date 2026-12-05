"""Repair exactly the newly opened source leaves and recheck the weakened whole case."""
import base64,gzip,hashlib,json,struct,subprocess,sys,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent;R=D.parents[1]
sha=lambda b:hashlib.sha256(b).hexdigest()
name=sys.argv[1];budget=int(sys.argv[2])
dirs={'fourteen':'rFTTTT-delete--274/complement-15','fifteen':'rTTTTT-delete--275'}
old=D.parent/dirs[name];meta=json.loads((old/'receipt.json').read_bytes());prior=gzip.decompress((old/'proof.ptree.gz').read_bytes())
assert sha(prior)==meta['proof_raw_sha256']
bind=json.loads((D/(name+'-repair-input.json')).read_text());g=bind['guard'];drop=bind['delete']
assert g==[v for v in meta['guard'] if v!=drop] and bind['opened']==len(bind['examples'])
assert len(g)==(14 if name=='fourteen' else 15)
f=R/'input/inputs/formula.cnf';assert sha(f.read_bytes())==meta['source_sha256']
target=D/name;target.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory() as tmp:
    out=Path(tmp)/'tree.u16';pieces={};partial=[]
    def check(raw,q):
        out.write_bytes(raw);p=subprocess.run([str(R/'checked_tree_clean'),str(f),str(out),*map(str,q)],capture_output=True,check=True,text=True)
        v=json.loads(p.stdout);assert v['verified'] and len(raw)==v['operations']*2;return v
    for i,path in enumerate(bind['examples']):
        q=g+path;piece=target/(str(i)+'.ptree.gz');audit=target/(str(i)+'.json')
        if piece.is_file() and audit.is_file():
            previous=json.loads(audit.read_text());raw=gzip.decompress(piece.read_bytes())
            assert sha(raw)==previous['raw_sha256'] and previous['guard']==q and previous['check']['verified']
            pieces[tuple(path)]=raw;continue
        st=time.monotonic();run=subprocess.run([str(R/'original_tree'),str(f),str(out),str(budget),*map(str,q)],capture_output=True,text=True)
        rep=json.loads(run.stdout);assert rep['complete']==(run.returncode==0)
        if rep['complete']:
            raw=out.read_bytes();v=check(raw,q);pieces[tuple(path)]=raw;piece.write_bytes(gzip.compress(raw,mtime=0))
            audit.write_text(json.dumps(dict(guard=q,raw_sha256=sha(raw),check=v,budget=budget,elapsed=round(time.monotonic()-st,4)),indent=2)+'\n')
        else:partial.append(i)
    summary=dict(input_raw=sha(prior),formula=meta['source_sha256'],check_source=sha((R/'checked_tree.cpp').read_bytes()),old_guard=meta['guard'],drop=drop,guard=g,budget=budget,original_open=bind['opened'],repaired=len(pieces),open_indices=partial,repair_operations=sum(len(t)//2 for t in pieces.values()))
    if not partial:
        ops=struct.unpack('<'+'H'*(len(prior)//2),prior);at=len(ops);found=set()
        def replace(path):
            global at
            at-=1;v=ops[at]
            if not v:
                if path in pieces:found.add(path);return pieces[path]
                return b'\0\0'
            no=replace(path+(-v,));yes=replace(path+(v,));return yes+no+struct.pack('<H',v)
        raw=replace(());assert at==0 and found==set(pieces)
        v=check(raw,g);gz=gzip.compress(raw,mtime=0);(target/'verified.ptree.gz').write_bytes(gz)
        summary.update(verified_original=v,raw_sha256=sha(raw),gz_sha256=sha(gz))
    (target/'repair-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary),flush=True)

