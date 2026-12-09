"""Build disjoint groups of genuine multi-split Erdős 107 words and replay all proofs."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

wd = Path(__file__).resolve().parent
root = wd.parent
search = root/'e107search10'
builder = root/'e107direct10/build_cases.py'
runner = root/'lean-local/run.py'
lean_path = ':'.join(str(p) for p in (wd,root/'e107direct10',root/'e107native10'))
env = dict(os.environ, LEAN_PATH=lean_path, LEAN_NUM_THREADS='1')
data = json.loads((search/'formula.json').read_bytes())
source_commit = 'eeb3655635e783c36dcdfd44907803671f8ed7e0'
toolchain = 'Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6)'
session = 'sess-20261209-0442-6969b4'

def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def run(proof):
    slug,rows,treefile,receiptfile=proof
    src=wd/(slug+'.lean')
    receipt=wd/(slug+'.json')
    obj=wd/(slug+'.olean')
    ids=[row['case'] for row in rows]
    words=[row['word'] for row in rows]
    subprocess.run([sys.executable,str(builder),str(treefile),str(src),*map(str,ids)],check=True)
    r={'session':session,'base':source_commit,'version':toolchain,'module':slug,'case_indices':ids,'words':words,
       'sources':{src.name:digest(src),'DirectTree.lean':digest(root/'e107direct10/DirectTree.lean'),'build_cases.py':digest(builder)},
       'tree_snapshot':treefile.name,'snapshot_sha256':digest(treefile),'external_replay_sha256':digest(receiptfile),'commands':[]}
    commands=[['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',obj.name,src.name],['leanchecker','-v',slug]]
    for i,argv in enumerate(commands):
        start=time.monotonic()
        ret=subprocess.run([sys.executable,str(runner),*argv],env=env,cwd=wd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        r['commands'].append({'argv':argv,'exit':ret.returncode,'seconds':round(time.monotonic()-start,3),'stdout_stderr':ret.stdout})
        receipt.write_text(json.dumps(r,indent=2)+'\n')
        if ret.returncode:raise RuntimeError((slug,ret.returncode,ret.stdout[:1000]))
        if i==0:
            for idx in ids:
                name=f'E107.DirectTree.excludes_case{idx:03}'
                match=re.search(re.escape("'"+name+"' depends on axioms: [")+r'([^\]]*)\]',ret.stdout)
                if not match or not set(match[1].split(', '))<={'propext','Quot.sound'}:raise ValueError((slug,name,ret.stdout[:350]))
        else:assert f'replaying {slug}' in ret.stdout
    r['object_sha256']=digest(obj)
    r['accepted']=True
    receipt.write_text(json.dumps(r,indent=2)+'\n')
    print('accepted',slug,len(ids),ids,flush=True)
    # Proof objects can grow large. Preserve the verified object exactly in compact form.
    p=obj.with_suffix('.olean.zst')
    subprocess.run(['zstd','-q','-1','-f',str(obj),'-o',str(p)],check=True)
    subprocess.run(['zstd','-q','-t',str(p)],check=True)
    if slug!='MultiBatch000':obj.unlink()
    return r

def main():
    ps=argparse.ArgumentParser()
    ps.add_argument('packet',type=Path)
    ps.add_argument('verification',type=Path)
    ps.add_argument('--workers',type=int,default=3)
    ps.add_argument('--size',type=int,default=6)
    ps.add_argument('--maxrefs',type=int,default=14000)
    args=ps.parse_args()
    packet=args.packet.resolve();ver=args.verification.resolve()
    rows={r['case']:r for r in map(json.loads,packet.read_text().splitlines())}
    original=json.loads(ver.read_bytes()); available={r['case']:r for r in original['certificates']}
    assert set(rows)==set(available) and len(rows)==original['trees']
    done={577}
    pending=list(wd.glob('MultiBatch[0-9][0-9][0-9].json'))
    for p in pending:
        r=json.loads(p.read_bytes())
        if not r.get('accepted'):raise RuntimeError(f'unfinished batch {p}')
        done.update(r['case_indices'])
    check=[r for i,r in available.items() if i not in done and not data['cases'][i]['prev']]
    check.sort(key=lambda r:(r['refs'],r['case']))
    for c in check:
        i=c['case']
        assert c['word']==rows[i]['word']==data['cases'][i]['word']
    groups=[];group=[];refs=0
    for r in check:
        if group and (len(group)>=args.size or refs+r['refs']>args.maxrefs):
            groups.append(group);group=[];refs=0
        group.append(rows[r['case']]);refs+=r['refs']
    if group:groups.append(group)
    jobs=[(f'MultiBatch{len(pending)+i:03}',group,packet,ver) for i,group in enumerate(groups)]
    print('checking',len(check),'new direct words in',len(jobs),'groups of at most',args.size,flush=True)
    # Reserve the assignment upfront so ascending fragment names and case IDs remain reproducible.
    name=wd/(packet.stem+'-assignments.json')
    name.write_text(json.dumps({j[0]:[r['case'] for r in j[1]] for j in jobs},indent=2)+'\n')
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as executor:
        for f in concurrent.futures.as_completed([executor.submit(run,j) for j in jobs]):f.result()
if __name__=='__main__':main()
