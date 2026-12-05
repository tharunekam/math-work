"""Archive only the successful dependency closure of the actual global terminal contradiction."""
from pathlib import Path
import re,hashlib,json,zipfile
root=Path('terminal');top='W138Terminal';vis=set();ordered=[]
sha=lambda b:hashlib.sha256(b).hexdigest()
def visit(m):
 if m in vis:return
 vis.add(m);p=root/(m+'.lean');a=p.read_bytes();r=json.loads(p.with_suffix('.receipt.json').read_text())
 assert r['code']==0 and r['sha256']==sha(a) and r['olean_sha256']==sha(p.with_suffix('.olean').read_bytes()) and 'sorryAx' not in r['stdout']
 for dep in re.findall(r'(?m)^import (W138\w+)\s*$',a.decode()):
  if (root/(dep+'.lean')).is_file():visit(dep)
  else:assert (Path('raw-pages')/(dep+'.lean')).is_file()
 ordered.append(m)
visit(top)
raw=Path('W138GlobalTable.zip').read_bytes();rawhash=sha(raw);assert rawhash=='839b7553445a1dda8a5cb437a70f52d86a60f474aa3ab7cf21269085d1df1610'
manifest={'subject':'Contradiction from satisfaction of the exact global rows before 18723','original_LRAT_sha256':'3d3bf392fd32aee34d95e8d70a5624a0cb6133007eb13544888e9927b5a915b7','row_ids':[18723,18724,18725,18726],'global_table_commit':'91bbc10df205017d0f28ba99f5c9b64a6113e0f3','global_zip_sha256':rawhash,'modules_in_order':ordered,'terminal_source_sha256':sha((root/(top+'.lean')).read_bytes()),'terminal_receipt':json.loads((root/(top+'.receipt.json')).read_text()),'kernel_commit':'819816b2e0a3bf405af45ae5c7af2491d8f5bee6','lean_version':'4.33.1','prefix_semantic_status':'hypothesis, not supplied by this proof'}
print(len(ordered),manifest['terminal_receipt']['seconds'],manifest['terminal_source_sha256'])
files={'MANIFEST.json':(json.dumps(manifest,indent=2)+'\n').encode(),'W138GlobalTable.zip':raw}
for m in ordered:
 for suff in ['.lean','.receipt.json','.log']:files['terminal/'+m+suff]=(root/(m+suff)).read_bytes()
files['rebuild_terminal.py']=b'''"""Set LEAN to pinned Lean and place the rechecked global modules from W138GlobalTable.zip in a directory named raw-object before replay."""\nimport json,os,pathlib,subprocess\nd=pathlib.Path(__file__).resolve().parent\nmods=json.loads((d/"MANIFEST.json").read_text())["modules_in_order"]\nenv={**os.environ,"LEAN_PATH":str(d/"terminal")+":"+str(d/"raw-object")+":"+os.environ.get("LEAN_PATH","")}\nfor m in mods:subprocess.run([os.environ.get("LEAN","lean"),"-j1","-DwarningAsError=true","-o",m+".olean",m+".lean"],cwd=d/"terminal",env=env,check=True)\n'''
z=Path('W138Terminal.zip')
with zipfile.ZipFile(z,'w',zipfile.ZIP_DEFLATED) as f:
 for key,b in files.items():zi=zipfile.ZipInfo(key,(2026,12,5,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;f.writestr(zi,b)
print(z.resolve(),z.stat().st_size,sha(z.read_bytes()))
Path('TERMINAL_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
