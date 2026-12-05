"""Bind one retained root per Lean file with a stable interval theorem name."""
from pathlib import Path
import argparse,hashlib,json,shutil,sys,time
c=Path(__file__).resolve().parent
from check_compiled_sources import compile_files
from emit_direct_range import emit
from bind_archived_numeric import bind
from emit_projection_aggregate import layout
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('work',type=Path)
ap.add_argument('first',type=int,nargs='+')
ap.add_argument('--compiler',default=shutil.which('lean') or 'lean')
a=ap.parse_args();w=a.work.resolve();lean=a.compiler
support=w/'support';pages={r:i for i,(roots,_) in enumerate(layout(c,12)[0]) for r in roots}
for first in a.first:
 numeric=w/f'original-{first}'; exposed=json.loads((numeric/'sources.json').read_text());last=exposed['last'];root=w/f'bound-{first}'
 original=root/'source'; original.mkdir(exist_ok=True,parents=True);obj=root/'objects';obj.mkdir(exist_ok=True);source=root/'split-source';source.mkdir(exist_ok=True)
 oldtag=f'KeptSix{first}To{last}';tag=f'Retained{first}To{last}'
 for r in range(first,last+1):
  f=numeric/f'ProjectionLight{r}.lean'
  if hashlib.sha256(f.read_bytes()).hexdigest()!=exposed['source_sha256'][f.name]:raise ValueError('unexpected arithmetic source')
  bind(r,f.read_text(),pages[r],source)
 # One parent per compilation unit bounds the largest import closure.
 data=emit(source,source,tag,list(range(first,last+1)),first,last,1)
 # Public statement is exactly the original concrete KeptSix interval interface.
 leaf=oldtag+'Interval';alias=source/(leaf+'.lean')
 alias.write_text('module\npublic import '+tag+'Interval\npublic section\nnamespace Erdos132.Coverage.'+oldtag+'\n'+
    'theorem classify (i : Catalogue.Id) (lo : '+str(first)+' ≤ i.val) (hi : i.val ≤ '+str(last)+')\n'+
    '    (six : Catalogue.sites i = 6) (live : ReducedExcluded.excluded i = false) (t : TriangleJoin.Triple) :\n'+
    '    ProjectionFinish.Classified (ProjectionFinish.ambient (Catalogue.codes i) t) :=\n'+
    '  '+tag+'.classify i lo hi six live t\nend Erdos132.Coverage.'+oldtag+'\n#print axioms Erdos132.Coverage.'+oldtag+'.classify\n')
 data['source_sha256'][alias.name]=hashlib.sha256(alias.read_bytes()).hexdigest(); data['order'].append(leaf)
 (source/(oldtag+'-manifest.json')).write_text(json.dumps(data,indent=2)+'\n')
 for name in data['order']:
  f=source/(name+'.lean');receipt=obj/(name+'.checked.json')
  if receipt.exists():
   j=json.loads(receipt.read_bytes())
   if (j['exit']==0 and j['source_sha256']==data['source_sha256'][f.name] and
       j['object_sha256']==hashlib.sha256((obj/(name+'.olean')).read_bytes()).hexdigest()):continue
  attempts=0
  while True:
   try:
    compile_files(lean,source,[numeric,support],obj,data['source_sha256'],[name]);break
   except Exception as e:
    code=getattr(e,'returncode',None)
    if code not in [-9,137] or attempts>=5:raise
    attempts+=1;print('memory-limited retry',name,attempts,flush=True);time.sleep(12*attempts)
 # Preserve the earlier four-root source as the provenance of its partial objects.
 for n in data['order']:
  dst=original/(n+'.lean')
  if dst.exists() and dst.read_bytes()!=(source/(n+'.lean')).read_bytes():
   prior=original/(n+'.initial-four');prior.write_bytes(dst.read_bytes())
  dst.write_bytes((source/(n+'.lean')).read_bytes())
 index=original/(oldtag+'-manifest.json')
 if index.exists():(original/(oldtag+'-initial-four.json')).write_bytes(index.read_bytes())
 index.write_text(json.dumps(data,indent=2)+'\n')
 print('FULL SPLIT RETAINED WINDOW',first,last,'all proofs checked',flush=True)
