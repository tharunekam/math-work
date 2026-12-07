"""Compile the twenty modules for the fixed residue family 135 and verify its exact phase-root declaration."""
import hashlib,json,re,subprocess,sys,zipfile
from pathlib import Path
area=Path(__file__).resolve().parent;origin=area.parent/'cutoff139.zip'
sha=lambda data:hashlib.sha256(data).hexdigest()
z=zipfile.ZipFile(origin)
classes=re.fullmatch(r'\d{3}',sys.argv[1])
assert classes
family=classes[0]
names=z.read('sources/modules.txt').decode().splitlines()
names=[n for n in names if n.startswith('Kernel139P'+family)]
leaf_names=[n for n in names if 'L' in n]
names=leaf_names[2:]+leaf_names[:2]+[n for n in names if n not in leaf_names]
rows={}
pins={r['module']:r for r in json.loads((area.parent/'139check/worker/finite139/receipts/lean-source-manifest.json').read_bytes())['rows']}
for n in names:
 original=z.read('sources/'+n+'.lean')
 assert sha(original)==pins[n]['sha256']
 leaf='L' in n
 if leaf:subprocess.run([sys.executable,area/'convert.py',n],check=True,stdout=subprocess.DEVNULL)
 else:
  s=original.decode()
  decls=re.findall(r'(?m)^theorem (\w+) :',s)
  for d in decls:
   if '#print axioms Fleet687.Exact139.'+d+'\n' not in s:s+='\n#print axioms Fleet687.Exact139.'+d+'\n'
  (area/(n+'.lean')).write_text(s)
  assert s.startswith(original.decode())
 source=(area/(n+'.lean')).read_bytes();receipt=area/(n+'.json');obj=area/(n+'.olean')
 current=json.loads(receipt.read_bytes()) if receipt.exists() else {}
 if current.get('exit')!=0 or current.get('source_sha256')!=sha(source) or not obj.is_file() or sha(obj.read_bytes())!=current.get('object_sha256'):
  subprocess.run([sys.executable,area/'check.py',n],check=True,stdout=subprocess.DEVNULL)
 current=json.loads(receipt.read_bytes());assert current['exit']==0 and not current['stderr']
 pubs=re.findall(r"'([^']+)' depends on axioms:",current['stdout'])
 contract=re.findall(r'^#print axioms (\S+)',source.decode(),re.M)
 assert set(pubs)==set(contract) and len(pubs)==len(contract)>0
 rows[n]={'input':sha(original),'source':sha(source),'object':current['object_sha256'],'public':pubs,'peak_kib':current['peak_kib'],'cpu':current['user_seconds']+current['system_seconds'],'elapsed':current['wall_seconds']}
 (area/('family-'+family+'-progress.json')).write_text(json.dumps(rows,indent=2)+'\n')
 print(n,len(pubs),current['wall_seconds'],flush=True)
assert names[-1]=='Kernel139P'+family+'Root'
summary={'family':family,'original_zip_sha256':sha(origin.read_bytes()),'modules':len(rows),'reports':sum(len(v['public']) for v in rows.values()),'root':rows[names[-1]],'bounded_family_only':True,'whole_interval_proved':False,'rows':rows}
(area/('family-'+family+'.json')).write_text(json.dumps(summary,indent=2)+'\n')
