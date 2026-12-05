"""Archive the exact 146-file proof, compiler diagnostics and imports for the W126 optimum."""
from pathlib import Path
import gzip,hashlib,io,json,re,tarfile
here=Path(__file__).resolve().parent
outer=here.parent.parent
convex=outer/'w140-h4-r1-h1/convex'
mods=outer/'w140-h4-r1-h1/stream/modules'
alt=here/'optimal/alternative'
final=json.loads((alt/'receipts/complete.json').read_bytes())
table=final['transitive_olean_sha256']
assert final['transitive_modules']==len(table)==146 and final['exit']==0
def sha(b):return hashlib.sha256(b).hexdigest()
files={}
for name,obj_sha in table.items():
    if name in ['Family4FromChains','OptimalFamiliesFromChains']:rp=alt/'receipts'/(name+'.json')
    elif name in ['W140ConvexMiddle','W140ConvexSix']:rp=convex/('middle-final.json' if name.endswith('Middle') else 'six.json')
    elif name.startswith('F4') or name=='Points4':rp=here/'optimal/receipts'/(name+'.json')
    else:rp=here/'bounded/receipts'/(name+'.json')
    r=json.loads(rp.read_bytes()); src=mods/r['bundle']/(name+'.lean')
    source=src.read_bytes()
    assert sha(source)==r['source_sha256']==r['original_sha256'] and r['compiled_files_sha256'][name+'.olean']==obj_sha
    assert r['exit']==0 and not r['stderr']
    diagnostics=[json.loads(line) for line in r['stdout'].splitlines() if line.strip()]
    assert all(x['severity'] not in ('warning','error') for x in diagnostics)
    for dep in re.findall(r'(?m)^import ([A-Za-z_0-9.]+)$',source.decode()):
        if dep not in ['Lean','Init','Std']:assert table[dep]==r['certified_inputs'][dep+'.olean']
    files['src/'+name+'.lean']=source
    files['receipts/'+name+'.json']=rp.read_bytes()
files['complete.json']=(alt/'receipts/complete.json').read_bytes()
files['check_w126_alternate.py']=(convex/'check_w126_alternate.py').read_bytes()
for filename in ['search.py','build.py','move_heights.py','check.py','optimal-three.json']:
    files['coordinates/'+filename]=(here/filename).read_bytes()
archive=io.BytesIO()
with tarfile.open(fileobj=archive,mode='w',format=tarfile.USTAR_FORMAT) as t:
    for n,s in sorted(files.items()):
        entry=tarfile.TarInfo(n);entry.size=len(s);entry.mode=0o644;entry.mtime=0
        t.addfile(entry,io.BytesIO(s))
packed=gzip.compress(archive.getvalue(),compresslevel=9,mtime=0)
file=alt/'optimum-accepted.tar.gz';file.write_bytes(packed);assert file.read_bytes()==packed
print(len(files),len(packed),sha(packed))
