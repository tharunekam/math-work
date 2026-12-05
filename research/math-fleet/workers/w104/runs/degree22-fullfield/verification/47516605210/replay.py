import argparse,ast,hashlib,json,re,zipfile
from pathlib import Path
args=argparse.ArgumentParser()
args.add_argument('archive',type=Path)
args.add_argument('output',type=Path)
opts=args.parse_args()
path=opts.archive
P=opts.output
P.mkdir(parents=True,exist_ok=True)
sha=lambda data:hashlib.sha256(data).hexdigest()
raw=path.read_bytes()
assert len(raw)==28164545 and sha(raw)=='0e843109d814bf0cd68512c6e25cba9d79388a9fc7f3282001fab33c5d255de6'
with zipfile.ZipFile(path) as z:
 assert z.testzip() is None
 files={i.filename:{'bytes':i.file_size,'sha256':sha(z.read(i))} for i in z.infolist() if not i.is_dir()}
 v=json.loads(z.read('results/verification.json'))
 assert v['commit']=='c6f65c3d14802f1aa67f7afab17727c58bfe62c5' and v['accepted']
 assert '4.33.1' in v['version']
 mods=['S_oeis_a401119','Degree22Foundation','Degree22Window']+[f'Degree22Batch{i:02d}' for i in range(8)]+['Audit']
 items={m['module']:m for m in v['modules']}
 assert set(items)==set(mods)
 for module in mods:
  m=items[module]
  assert m['accepted'] and m['exit_code']==0
  src=('degree22-modules/OMAStatements/' if module=='S_oeis_a401119' else 'degree22-modules/')+module
  assert m['source']==files[src+'.lean']['sha256'] and files[src+'.olean']['bytes']>0
  assert json.loads(z.read(f'results/{module}.json'))==m
 logs=z.read('results/Audit.log').decode().splitlines();assert logs==items['Audit']['audits']
 names=[f'MathFleet.W104.Degree22.negative{i:03d}_checked' for i in range(166)]+['MathFleet.W104.Degree22.degree22_log_collision_six']
 assert logs==[f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
 groups={}
 for i in range(8):
  txt=z.read(f'degree22-modules/Degree22Batch{i:02d}.lean').decode()
  for g,data,t in re.findall(r'def negative(\d{3}) : List .*? :=\s*(\[.*?\])\ntheorem negative(\d{3})_checked : negative\d{3}\.all degree22LogRowCheck=true := by decide \+kernel',txt,re.S):
   assert g==t and int(g) not in groups
   groups[int(g)]=ast.literal_eval(data)
 assert set(groups)==set(range(166))
 ds=[d for g in groups.values() for d,target,x in g]
 assert len(ds)==len(set(ds))==10561
 assert all(len(triples)==3 and len({int(t[0]) for t in triples})==3 for g in groups.values() for _,_,triples in g)
 (P/'archive-files.json').write_text(json.dumps(files,indent=2)+'\n')
 rawfiles=['results/verification.json','results/Audit.log','results/Degree22Window.log','degree22-modules/Audit.lean']
 for f in rawfiles: (P/Path(f).name).write_bytes(z.read(f))
 receipt={'run':47516605210,'run_url':'https://github.com/tharunekam/math-work/actions/runs/47516605210','job':145663433772,'job_url':'https://github.com/tharunekam/math-work/actions/runs/47516605210/job/145663433772','head':v['commit'],'artifact_id':15933543257,'artifact_sha256':sha(raw),'artifact_bytes':len(raw),'archive_authenticated_download':True,'zip_integrity_checked':True,'version':v['version'],'accepted_modules':len(mods),'batches':8,'groups':len(groups),'distinct_representatives':len(ds),'imported_axiom_audits':len(logs),'allowed_axioms':['propext','Classical.choice','Quot.sound'],'official_census_scope':'Full-field six-input witness certificates and transfer to the canonical differential-uniformity lower bound. The separate finite chart coverage and combined count theorem have their own verification runs.','reference_results_sha256':files['results/verification.json']['sha256'],'reference_audit_log_sha256':files['results/Audit.log']['sha256']}
 (P/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
 print(json.dumps(receipt))
