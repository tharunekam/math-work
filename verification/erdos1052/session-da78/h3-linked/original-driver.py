"""Replay the 65-cell closure and extend it by two exact cells."""
import concurrent.futures as cf
import hashlib, json, os, re, subprocess, sys, tarfile, time
from pathlib import Path
HERE=Path(__file__).resolve().parent
P=HERE.parent.parent
ROOT=Path.cwd()
WORK=ROOT/'native'
EVIDENCE=ROOT/'evidence'
SHA=lambda b:hashlib.sha256(b).hexdigest()
BOUNDS=[0,68,249,430,615,653,657]
NAMES=['WitegClosedUnion65.ordinary_iff_784','H3Check11621.accepted','H3Check14449.accepted',
       'H3AfterTwo.counts','H3Linked.ordinary','H3Linked.both','H3Linked.from_855']
def require(test,msg):
    if not test:raise RuntimeError(msg)
def read_inputs():
    path=ROOT/'verification/erdos1052/witeg-forest/stream-transport-324f/union65-native.tar.gz'
    require(SHA(path.read_bytes())=='694452576f86499b548ce0883c85a5f9ae18b9fcd305d2b405847799c0907ae8','archive')
    with tarfile.open(path) as t:
        closure=t.extractfile('proof-closure.json').read()
        require(SHA(closure)=='7b415a1de3106934468782e944bd0fe3b1f4f5bdd389e896fadd9c1678d4565c','manifest')
        rows=json.loads(closure)
        require(len(rows)==653 and rows[-1]['module']=='StreamClosedUnion65','closure')
        files={r['module']:t.extractfile('proof-sources/'+r['module']+'.lean').read() for r in rows}
    for d,pin,names in [(P,'06907d9d0e2bf36b455d92e2fadb71c43a7f9ae94608079e27ac1ffbeb49dc19',['Packed11621','Packed14449']),
                        (P/'extension','9788739e6bb16e251bbfc89973a0a209f91bf6d4d42332c311ab3f7e77eecd49',['H3AfterTwo'])]:
        raw=(d/'receipt.json').read_bytes()
        require(SHA(raw)==pin,'earlier receipt')
        rec=json.loads(raw)
        for m in names:
            files[m]=(d/(m+'.lean')).read_bytes()
            rows.append(dict(module=m,source_sha256=rec['sources'][m+'.lean']['sha256'],
                object_sha256=rec['objects'][m+'.olean']['sha256'],
                imports=['PureNumericDefault'] if m.startswith('Packed') else ['WitegUnion65Bridge324f','Packed11621','Packed14449']))
    files['H3Linked']=(HERE/'H3Linked.lean').read_bytes()
    rows.append(dict(module='H3Linked',imports=['StreamClosedUnion65','H3AfterTwo'],
                     source_sha256='6842d0d8c467bfbf8bbd21cbfe86d04dcb1a90a15e1a4b855321a31f4f57a2e8',object_sha256=None))
    done=set()
    for r in rows:
        m=r['module']
        require(re.fullmatch('[A-Za-z0-9_]+',m) and m not in done and SHA(files[m])==r['source_sha256'],m)
        imports=re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)',files[m].decode(),re.M)
        require(set(imports)==set(r['imports']),'imports '+m)
        require(all(k in done or k=='Init' or k.startswith('Init.') for k in imports),'graph '+m)
        done.add(m)
    require(len(done)==657,'module count')
    return rows,files

def run(cmd):
    start=time.monotonic()
    p=subprocess.run(['timeout','--kill-after=15s','480s',*cmd],cwd=WORK,capture_output=True,text=True,
        env={**os.environ,'LEAN_PATH':str(WORK)})
    return dict(argv=cmd,exit=p.returncode,seconds=round(time.monotonic()-start,3),stdout=p.stdout,stderr=p.stderr)

def main(phase):
    rows,files=read_inputs()
    if phase=='inputs':
        print('All 657 authenticated sources have their complete import set in dependency order.')
        return
    n=int(phase)
    version=subprocess.check_output(['lean','--version'],text=True)
    require('819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,'compiler pin')
    start,end=BOUNDS[n:n+2]
    output=EVIDENCE/str(n)
    output.mkdir(parents=True)
    WORK.mkdir(exist_ok=True)
    (output/'lean-version.txt').write_text(version)
    completed=set()
    for r in rows[:start]:
        m=r['module']
        i=next(i for i in range(n) if (EVIDENCE/str(i)/(m+'.json')).exists())
        rec=json.loads((EVIDENCE/str(i)/(m+'.json')).read_text())
        require(rec['verified'] and SHA((WORK/(m+'.olean')).read_bytes())==rec['object'],m)
        completed.add(m)
    todo={r['module']:r for r in rows[start:end]}
    def build(r):
        m=r['module']
        f=m+'.lean'
        o=m+'.olean'
        (WORK/f).write_bytes(files[m])
        require(not (WORK/o).exists(),'unexpected object '+m)
        rc=dict(input=r,verified=False,commands=[])
        try:
            for cmd in [['lean','-j1','-s','65536','-DElab.async=false','-DwarningAsError=true','-o',o,f],
                        ['leanchecker','-v',m]]:
                log=run(cmd)
                rc['commands'].append(log)
                require(not log['exit'] and 'sorryAx' not in log['stdout']+log['stderr'],str(log)[-2400:])
                if cmd[0]=='lean':
                    rc['object']=SHA((WORK/o).read_bytes())
                    rc['historical_match']=None if not r['object_sha256'] else rc['object']==r['object_sha256']
                else:
                    require('replaying '+m in log['stdout']+log['stderr'],'no replay marker '+m)
            rc['verified']=True
        finally:
            (output/(m+'.json')).write_text(json.dumps(rc,indent=2)+'\n')
    futures={}
    with cf.ThreadPoolExecutor(2 if n in (4,5) else 3) as pool:
        while todo or futures:
            for m,r in list(todo.items()):
                if len(futures)>=(2 if n in (4,5) else 3):break
                if any(k in files and k not in completed for k in r['imports']):continue
                futures[pool.submit(build,r)]=m
                del todo[m]
            require(futures,'no ready modules')
            finished,_=cf.wait(tuple(futures),return_when=cf.FIRST_COMPLETED)
            for future in finished:
                m=futures.pop(future)
                future.result()
                completed.add(m)
                if len(completed)%10==0 or not todo:print('checked',len(completed),m,flush=True)
    require(len(completed)==end,'incomplete stage')
    with tarfile.open(output/'native.tar.gz','w:gz',compresslevel=4) as t:
        for r in rows[start:end]:
            for ext in ['.lean','.olean']:
                name=r['module']+ext
                t.add(WORK/name,arcname=name)
    if end!=657:return
    audit='import H3Linked\n\n'+''.join('#print axioms '+q+'\n' for q in NAMES)
    (WORK/'Audit.lean').write_text(audit)
    (output/'Audit.lean').write_text(audit)
    log=run(['lean','-j1','-DElab.async=false','-DwarningAsError=true','Audit.lean'])
    (output/'audit.json').write_text(json.dumps(log,indent=2)+'\n')
    require(log['exit']==0 and not log['stderr'],'audit command')
    reports=[' '.join(l.split()) for l in log['stdout'].splitlines() if l.strip()]
    require(len(reports)==len(NAMES),'audit length')
    for expected,report in zip(NAMES,reports,strict=True):
        m=re.fullmatch("'"+re.escape(expected)+r"' depends on axioms: \[([^\]]*)\]",report)
        require(report=="'"+expected+"' does not depend on any axioms" or
            m and set(m[1].split(', '))<={'propext','Classical.choice','Quot.sound'},report)
    receipts=[json.loads(f.read_text()) for f in EVIDENCE.glob('*/*.json') if f.name!='audit.json']
    require(len(receipts)==657 and all(r['verified'] for r in receipts),'module receipts')
    summary=dict(session='sess-20261209-2323-e6b4',modules=len(receipts),commands=sum(len(r['commands']) for r in receipts),
        mismatched_objects=[r['input']['module'] for r in receipts if r['historical_match'] is False],
        axioms=reports,remaining=[783,72],stock_verdict=None)
    print(json.dumps(summary))
    (output/'linked.json').write_text(json.dumps(summary,indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1])
