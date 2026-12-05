"""Search the unchanged stock-compatible proof format for a smaller unsplit certificate."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys
from datetime import datetime,timezone
root=Path('/dev/shm/w840-generation')
scratch=Path('/dev/shm/w840-extra-seeds')
audit=Path('w840-local/packing/numeric-search.jsonl').resolve()
scratch.mkdir(exist_ok=True)
work=scratch/'worker'
work.mkdir(exist_ok=True)
for name in ['solve_case.py','render.py','GeometryWriter.py','Bridge.lean']:
    source=root/'worker'/name
    if not source.exists():
        source=root/'worker'/'research/math-fleet/workers/w840'/name
    if not source.exists():
        found=list((root/'worker').rglob(name))
        if len(found)!=1:raise Exception((name,found))
        source=found[0]
    shutil.copyfile(source,work/name)
cadical=Path('/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical')
env={**os.environ,'E107_SUPPORT':str(root/'support'),'TMPDIR':str(scratch)}
history=[json.loads(l) for l in audit.read_text().splitlines()] if audit.exists() else []
best=min([638608]+[r.get('source_bytes',9999999) for r in history])
for seed in [13,37,53,1,5,17,29,41,43,47,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163]:
    if any(r.get('seed')==seed for r in history):continue
    case=work/'cases'/'root'/str(seed)
    subprocess.run([sys.executable,work/'solve_case.py','root',str(seed),cadical],check=True,env=env)
    rec=json.loads((case/'receipt.json').read_bytes())
    assert rec['verdict']=='UNSAT_INDEPENDENT_RUP_REPLAY' and rec['input_sha256']=='be20aed87919c4b6c18ee05dbd063fec54594f1b750c17ea4dd7fd7986ec4e96'
    # The exact original source remains immutable. Only render competitive new certificates.
    if rec['rup_steps']<=5200 and rec['hint_references']<=132000:
        subprocess.run([sys.executable,work/'render.py','root',str(seed)],check=True,env=env)
        result=json.loads((case/'candidate.json').read_bytes())
        rec['source_bytes']=result['source_bytes'];rec['source_sha256']=result['sha256']
        if result['source_bytes']<best:
            best=result['source_bytes']
            dest=scratch/'best';dest.mkdir(exist_ok=True)
            for n in ['candidate.lean','candidate.json',rec['file'],'receipt.json']:
                shutil.copyfile(case/n,dest/n)
    rec['checked_at']=datetime.now(timezone.utc).isoformat()
    with audit.open('a') as f:f.write(json.dumps(rec,separators=(',',':'))+'\n')
    print(seed,rec['rup_steps'],rec['hint_references'],rec.get('source_bytes'),best,flush=True)
    if best<=524288:break
    shutil.rmtree(case)
