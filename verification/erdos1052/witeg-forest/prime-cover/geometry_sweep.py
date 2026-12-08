#!/usr/bin/env python3
"""Plan, verify and reconcile the per-row prime-covering Lean geometry sweep."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,json,os,re,subprocess,sys
from replay_row import make_tree

SMOKE=(5849,7873)
SHARDS=128
EXPECTED_PAYLOAD='1d7785416d9fe38f65d27128f885800e5e8cd57d014149a67886f914f3acef76'
ALLOWED={'propext','Classical.choice','Quot.sound'}

def require(ok,message):
    if not ok:raise ValueError(message)

def digest(b):return sha256(b).hexdigest()

def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()

def read_manifest(path):
    m=json.loads(path.read_text());rows=m['rows']
    require(len(rows)==len({r['w'] for r in rows})==922,'Expected exactly 922 unique bases')
    require(sum(r['states'] for r in rows)==473317 and sum(r['edges'] for r in rows)==472395,'Wrong tree totals')
    return m

def partition(m):
    buckets={str(i):[] for i in range(SHARDS)};totals=[0]*SHARDS
    for r in sorted((r for r in m['rows'] if r['w'] not in SMOKE),key=lambda r:(-r['states'],r['w'])):
        i=min(range(SHARDS),key=lambda j:(totals[j],j));buckets[str(i)].append(r['w']);totals[i]+=r['states']
    for w in SMOKE:buckets['smoke-'+str(w)]=[w]
    return buckets

def payload(path):
    h=sha256()
    with gzip.open(path,'rb') as f:
        while chunk:=f.read(2**20):h.update(chunk)
    require(h.hexdigest()==EXPECTED_PAYLOAD,'Unrecognized arithmetic archive payload')
    return h.hexdigest()

def success(path):
    data=json.loads(path.read_text())
    require(data and all(r['exit_code']==0 for r in data),'Failed or empty proof receipt: '+path.name)
    return data

def audit_row(work,w,manifest_row):
    floors=success(work/'prime-floor-verified.json');bridges=success(work/'floor-bridge-verified.json')
    branches=success(work/'covered-branches.json');closure=success(work/'guarded-closure-verified.json')
    m=manifest_row;tree=json.loads((work/f'tree-{w}.json').read_text())
    require(digest(json.dumps(tree,separators=(',',':')).encode())==m['tree_sha256'],'Wrong state-and-edges digest')
    require(len(floors)==len({r['block'] for r in floors}),'Duplicate floor block')
    require(sum(len(r['ordinals']) for r in floors)==sum(m['counts'][1:]),'Missing arithmetic observations')
    require(len(branches)==len({r['tree_node'] for r in branches})==m['counts'][2],'Missing expansion theorem')
    require(sum(r['children'] for r in branches)==m['edges'],'Missing certified edges')
    ids=[i for r in closure for i in r['tree_nodes']];require(sorted(ids)==list(range(m['states'])),'Missing or duplicated root nodes')
    rootsig=f'WitegRow{w}.root_excluded';final=closure[-1]['stdout'];require(rootsig in final,'Missing root theorem')
    require(f'WitegRow{w}.all_arithmetic_floors' in bridges[-1]['stdout'],'Missing complete floor theorem')
    for recset in [floors,bridges,branches,closure]:
        for rec in recset:
            out=rec.get('stdout','')
            for ax in re.findall(r'depends on axioms: \[([^]]*)\]',out):
                require({v.strip()for v in ax.split(',')}<=ALLOWED,'Nonstandard axiom in '+out)
    proof_data={'floor':floors,'bridges':bridges,'edges':branches,'closure':closure}
    hs={}
    for name,records in proof_data.items():
        for r in records:
            n=r.get('module')
            if not n:n=f"Floor{r['block']:03d}" if name=='floor' else f"Covered{r['tree_node']:03d}"
            src=work/(n+'.lean');want=r.get('source_sha256',r.get('sha256'))
            require(digest(src.read_bytes())==want,'Source hash changed: '+src.name)
            hs[n]=want
    return {'w':w,'states':m['states'],'edges':m['edges'],'counts':m['counts'],
            'tree_sha256':m['tree_sha256'],'floor_blocks':len(floors),'proof_module_count':len(hs),
            'proof_source_set_sha256':digest(canonical(hs)),'root_theorem':rootsig,'root_axiom_report':final.strip()}

def main():
    ap=ArgumentParser(description=__doc__);ap.add_argument('action',choices=['plan','worker','summary'])
    ap.add_argument('--manifest',type=Path,required=True);ap.add_argument('--archive',type=Path)
    ap.add_argument('--repo',type=Path,default=Path.cwd());ap.add_argument('--slot')
    ap.add_argument('--out',type=Path);ap.add_argument('--parts',type=Path)
    ap.add_argument('--scope',choices=['full','smoke'],default='smoke');ap.add_argument('--lean',default='lean')
    ap.add_argument('--sha',default=os.environ.get('GITHUB_SHA','local'))
    args=ap.parse_args();m=read_manifest(args.manifest);buckets=partition(m);by_w={r['w']:r for r in m['rows']}
    manifest_hash=digest(args.manifest.read_bytes());slots={str(i) for i in range(SHARDS)} if args.scope=='full' else set()
    slots.update('smoke-'+str(w) for w in SMOKE)
    if args.action=='plan':
        print(json.dumps({'manifest_sha256':manifest_hash,'payload_sha256':EXPECTED_PAYLOAD,'scope':args.scope,
                          'slots':{k:buckets[k]for k in sorted(slots)},'matrix':list(range(SHARDS))},separators=(',',':')))
        return
    if args.action=='worker':
        require(args.slot in slots,'Unknown or out-of-scope slot');payload(args.archive);out=args.out;out.mkdir(parents=True,exist_ok=True)
        todo=set(buckets[args.slot]);checked=[]
        with gzip.open(args.archive,'rt') as src:
            for line in src:
                row=json.loads(line);w=row['w']
                if w not in todo:continue
                with TemporaryDirectory(prefix=f'geom-{w}-',dir=os.environ.get('RUNNER_TEMP')) as td:
                    td=Path(td);archive=td/'one.jsonl.gz';archive.write_bytes(gzip.compress(line.encode(),mtime=0));build=td/'build'
                    prog=Path(__file__).with_name('replay_row.py')
                    with (out/f'build-{w}.log').open('w') as log:
                        proc=subprocess.run([sys.executable,'-u',str(prog),'--repo',str(args.repo),'--archive',str(archive),
                                             '--w',str(w),'--work',str(build),'--lean',args.lean,'--split-arithmetic'],stdout=log,stderr=subprocess.STDOUT)
                    if proc.returncode:
                        print((out/f'build-{w}.log').read_text()[-4000:],file=sys.stderr);proc.check_returncode()
                    result=audit_row(build,w,by_w[w]);(out/f'row-{w}.json').write_text(json.dumps(result,indent=2)+'\n')
                    checked.append(w);print(f'Kernel-checked {w} ({result["states"]} states)',flush=True)
        require(set(checked)==todo and len(checked)==len(todo),'Missing input rows')
        receipt={'sha':args.sha,'manifest_sha256':manifest_hash,'payload_sha256':EXPECTED_PAYLOAD,'slot':args.slot,'bases':sorted(checked)}
        (out/'slot.json').write_text(json.dumps(receipt,indent=2)+'\n');return
    seen={};got_slots=set()
    for f in args.parts.rglob('slot.json'):
        v=json.loads(f.read_text());slot=v['slot']
        require(slot in slots and slot not in got_slots,'Unexpected or repeated geometry shard')
        require(v['sha']==args.sha and v['manifest_sha256']==manifest_hash and v['payload_sha256']==EXPECTED_PAYLOAD,'Mixed input revision')
        require(v['bases']==sorted(buckets[slot]),'Incomplete shard manifest');got_slots.add(slot)
        for w in v['bases']:
            r=json.loads((f.parent/f'row-{w}.json').read_text());require(w not in seen and r['w']==w,'Duplicated or misidentified base')
            require(all(r[k]==by_w[w][k] for k in ('states','edges','counts','tree_sha256')),'Final row/manifest disagreement')
            require(r['root_theorem']==f'WitegRow{w}.root_excluded','Wrong root theorem');seen[w]=r
    require(got_slots==slots,'Incomplete shard set')
    expected={w for k in slots for w in buckets[k]};require(set(seen)==expected,'Incomplete final base set')
    report={'sha':args.sha,'manifest_sha256':manifest_hash,'payload_sha256':EXPECTED_PAYLOAD,'scope':args.scope,
            'checked_bases':len(seen),'states':sum(r['states'] for r in seen.values()),'edges':sum(r['edges'] for r in seen.values()),
            'theorem_scope':'Finite row closure under the three explicitly stated local realization conditions; this does not establish the open number-theory claim.',
            'rows':[seen[w] for w in sorted(seen)]}
    args.out.parent.mkdir(parents=True,exist_ok=True);args.out.write_text(json.dumps(report,indent=2)+'\n')
    print(report['checked_bases'],report['states'],report['edges'])
if __name__=='__main__':main()
