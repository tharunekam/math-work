"""Search for a compact, independently replayed certificate for the single registered case."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib, json, os, shutil, subprocess, sys
from solve_case import PINS, TARGET, WORKER, SUPPORT, solve
from GeometryWriter import write_geometry

root = WORKER.parent
repo = root.parents[3]
cases = WORKER / 'cases' / 'root'
out = root / 'generated'
out.mkdir(exist_ok=True)
cases.mkdir(parents=True, exist_ok=True)
support_manifest = json.loads((WORKER/'support.json').read_text())
for path, sha in support_manifest.items():
    assert subprocess.check_output(['git','hash-object',str(SUPPORT/path)],text=True).strip()==sha
assert PINS[-1]==(11,12,13,False)
solve.PINS=PINS
solve.geometric_cnf.FIXED=PINS
solve.VARS,solve.ROWS=solve.geometric_cnf.instance()
seed19=cases/'19'
seed19.mkdir(exist_ok=True)
shutil.copyfile(root/'certificates/seed19.lrat.gz',seed19/'seed-19.lrat.gz')
shutil.copyfile(root/'checks/seed19/receipt.json',seed19/'receipt.json')
cadical=os.environ['E107_CADICAL']
results=[]
def run_seed(k):
    label=str(k)
    if label!='19':
        subprocess.run([sys.executable,str(WORKER/'solve_case.py'),'root',label,cadical],check=True)
    return label
def vivify(pair):
    label,ratio=pair
    subprocess.run([sys.executable,str(WORKER/'strengthen.py'),label,str(ratio)],check=True)
    return label+'v'+str(ratio)
def stats(label):
    row=json.loads((cases/label/'receipt.json').read_text())
    assert tuple(tuple(x) for x in row['units'])==PINS and row['verdict']=='UNSAT_INDEPENDENT_RUP_REPLAY'
    return row
def generate(label):
    meta=stats(label)
    jobdir=cases/label
    core=jobdir/'Geometry.lean'
    proof=write_geometry(jobdir/meta['file'],PINS,TARGET,core)
    content=core.read_bytes()+b'\n'+(WORKER/'DirectSuffix.lean').read_bytes()
    row=dict(label=label,bytes=len(content),sha256=hashlib.sha256(content).hexdigest(),proof=proof,
             trace_sha256=meta['lrat_sha256'],cnf_sha256=meta['input_sha256'])
    old=json.loads((out/'index.json').read_text()) if (out/'index.json').exists() else {'bytes':10**12}
    print(label,len(content),flush=True)
    if row['bytes']>=old['bytes']: return False
    (out/'index.json').write_text(json.dumps(row,indent=2)+'\n')
    (out/'candidate.lean').write_bytes(content)
    shutil.copyfile(jobdir/meta['file'],out/'certificate.lrat.gz')
    (out/'receipt.json').write_text(json.dumps(meta,indent=2)+'\n')
    subprocess.run(['git','-C',str(repo),'add','--',str(out)],check=True)
    subprocess.run(['git','-C',str(repo),'commit','-m',f'Erdos107 H4.R1.H4 generate {len(content)}-byte candidate from replayed {label} trace (0 candidate sorry; stock check pending)'],check=True)
    for attempt in range(4):
        p=subprocess.run(['git','-C',str(repo),'push','origin','HEAD:refs/heads/research/math-fleet/w389'])
        if not p.returncode:break
        subprocess.run(['git','-C',str(repo),'pull','--rebase','origin','research/math-fleet/w389'],check=True)
    else: raise RuntimeError('worker checkpoint could not be persisted')
    return len(content)<=524288

def main():
    for group in [['19'],[0,3,7,23,42,11,2,31],[6,10,18,24,36,45,52,66],[21,39,61,70,81,91]]:
        with ThreadPoolExecutor(max_workers=2) as ex:
            labels=list(ex.map(run_seed,group))
        labels.sort(key=lambda k:stats(k)['hint_references'])
        if group==['19'] and generate('19'):return
        candidates=[]
        with ThreadPoolExecutor(max_workers=2) as ex:
            for label in ex.map(vivify,[(s,r) for s in labels[:4] for r in (100,165)]):
                candidates.append(label)
        candidates.sort(key=lambda k:(stats(k)['hint_references']+stats(k)['rup_steps']*4))
        for label in candidates[:3]:
            if generate(label):return
        for label in candidates[:2]:
            for seed in (19,7):
                subprocess.run([sys.executable,str(WORKER/'shrink_core.py'),label,str(seed),cadical],check=True)
                alt=label+'c'+str(seed)
                if (cases/alt/'receipt.json').exists():
                    compact=vivify((alt,110))
                    if generate(compact):return
    print('Best candidate persisted; further packing or a verified split is required.',flush=True)
if __name__=='__main__':main()
