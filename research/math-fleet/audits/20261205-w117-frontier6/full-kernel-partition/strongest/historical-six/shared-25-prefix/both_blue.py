from pathlib import Path
import tempfile,hashlib,gzip,json,subprocess,time
d=Path(__file__).resolve().parent;h=d.parent;r=d.parents[3];form=r/'input/inputs/formula.cnf';sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(form.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
canon=json.loads((h/'w117-canonical-guard-order.json').read_bytes());ix=[1997,1998,2000,2002,2003,2004,2005,2006,2007,2008,2009,2010,2011,2012,2013,2014,2024,2025,2027,2029,2030,2031,2033,2035,2036];prefix=canon[ix[0]][:25]
assert all(canon[i][:25]==prefix for i in ix) and prefix[-4:]==[238,-207,202,219]
with tempfile.TemporaryDirectory(dir='/dev/shm') as td:
 t=Path(td);solver=r/'original_tree';auditor=r/'checked_tree';control=json.loads((h/'new-canonical-1998/direct-original.json').read_bytes());raw=gzip.decompress((h/'new-canonical-1998/source-1998.ptree.gz').read_bytes());assert sha(raw)==control['raw_sha256'];tree=t/'tree';tree.write_bytes(raw)
 chk=json.loads(subprocess.check_output([str(auditor),str(form),str(tree),*map(str,canon[1998])],text=True));assert chk==control['audit']
 for extra in [0]:
  guard=prefix+[-196,-187];deps={}
  for v in [196,187]:
   a=json.loads((d/(str(v)+'.json')).read_bytes());assert a['independent']['verified'] and a['guard']==prefix+[v];deps[v]=a['raw_sha256']
  nr=dict(guard=guard,extra_red=extra,prefix=prefix,formula_sha256=sha(form.read_bytes()),source_sha256=[sha((r/'original_tree.cpp').read_bytes()),sha((r/'checked_tree.cpp').read_bytes())],native_sha256=[sha(solver.read_bytes()),sha(auditor.read_bytes())],auditor_control=chk,proved_red_branch_source_trees=deps,max_visits=15000000,all_prefix_ids=[i for i,qs in enumerate(canon) if qs[:25]==prefix])
  start=time.monotonic();q=subprocess.run([str(solver),str(form),str(tree),'15000000',*map(str,guard)],capture_output=True,text=True);nr.update(solve_seconds=round(time.monotonic()-start,3),exit=q.returncode,stdout=q.stdout,stderr=q.stderr)
  if q.returncode==0 and json.loads(q.stdout)['complete']:
   out=tree.read_bytes();audit=json.loads(subprocess.check_output([str(auditor),str(form),str(tree),*map(str,guard)],text=True));assert audit['verified'];b=gzip.compress(out,6,mtime=0);(d/('both-blue.ptree.gz')).write_bytes(b);nr.update(independent=audit,raw_sha256=sha(out),compressed_sha256=sha(b),bytes=len(b))
  (d/('both-blue.json')).write_text(json.dumps(nr,indent=2)+'\n');print(extra,nr['stdout'].strip(),nr.get('independent'),flush=True)
