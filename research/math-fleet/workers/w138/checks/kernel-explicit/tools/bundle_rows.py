"""Archive successful nonoverlapping consecutive kernel checks with their exact canonical LRAT identities."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZIP_DEFLATED
import json,sys
base=Path(__file__).resolve().parent
p=base/'explicit-blocks/3d3bf392fd32-8'
first,stop=map(int,sys.argv[1:3])
assert first%8==0
name=f'rows-{first}-{stop}'
zipfile=base/'explicit-blocks'/(name+'.zip')
items={}
parts=[]
invocations=0
for off in range(first,stop,8):
    r=p/f'block{off}.checked.json'
    i=p/f'block{off}.identity.json'
    s=p/f'Block{off}.lean'
    d=json.loads(r.read_text());k=json.loads(i.read_text())
    width=min(8,stop-off)
    assert d['accepted'] and d['code']==0 and d['offset']==off and d['rows']==len(d['audits'])==width
    assert d['source_sha256']==sha256(s.read_bytes()).hexdigest()==k['source_sha256']
    assert d['identity_sha256']==sha256(i.read_bytes()).hexdigest()
    assert k['lrat_sha256']==d['trace_sha256']=='3d3bf392fd32aee34d95e8d70a5624a0cb6133007eb13544888e9927b5a915b7'
    fragments=d.get('fragments',[])
    invocations+=len(fragments) if fragments else 1
    for paths in fragments:
        fr=p/paths['receipt'];fs=p/paths['file'];q=json.loads(fr.read_text())
        assert q['accepted'] and q['code']==0 and q['source_sha256']==sha256(fs.read_bytes()).hexdigest()
        items[fr.name]=fr;items[fs.name]=fs
    parts.append(dict(first=off,count=width,sha256=d['source_sha256'],receipt_sha256=sha256(r.read_bytes()).hexdigest(),compiler_seconds=d['elapsed']))
    for f in [r,i,s]:items[f.name]=f
for filename in ('run_explicit_files.py','check_explicit_blocks.py','adaptive_rows.py','recore.py'):items['tools/'+filename]=base/filename
manifest=dict(start=first,exclusive_stop=stop,verified_rows=stop-first,kernel_exit_zero_invocations=invocations,lean_version=d['lean_version'],input_cnf_sha256=d['cnf_sha256'],original_lrat_sha256=d['trace_sha256'],whole_theorem_verified=False,
    scope='Closed positive RUP computations for these original learned rows, with original ordered antecedents and injective variable renaming preserved.',parts=parts)
with ZipFile(zipfile,'w',compression=ZIP_DEFLATED,compresslevel=6) as z:
    for k,f in items.items():z.write(f,k)
    z.writestr('MANIFEST.json',json.dumps(manifest,indent=2)+'\n')
with ZipFile(zipfile) as z:assert z.testzip() is None
manifest['zip_sha256']=sha256(zipfile.read_bytes()).hexdigest()
manifest['zip_bytes']=zipfile.stat().st_size
zipfile.with_suffix('.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(stop-first,len(parts),manifest['zip_bytes'],manifest['zip_sha256'])
