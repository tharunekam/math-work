"""Run the pure Lean kernel on every registered large-line model's upper bound."""
from pathlib import Path
import hashlib, gzip, json, os, subprocess, sys, time
root=Path(sys.argv[1]).resolve()
helpers=Path(sys.argv[2]).resolve()
stage=Path(sys.argv[3]).resolve();stage.mkdir(exist_ok=True)
shard=int(sys.argv[4]);shards=int(sys.argv[5])
limit=int(sys.argv[6]) if len(sys.argv)>6 else 19748
env={**os.environ,'LEAN_PATH':str(stage)}
def checked(n,expected=None):
 cmd=['lean','-j1','-DElab.async=false','-DwarningAsError=true','--json','-o',n+'.olean',n+'.lean']
 t=time.monotonic();a=subprocess.run(cmd,cwd=stage,env=env,capture_output=True,timeout=2000)
 report={'module':n,'command':cmd,'source_sha256':hashlib.sha256((stage/(n+'.lean')).read_bytes()).hexdigest(),
  'elapsed':time.monotonic()-t,'exit':a.returncode,'stdout':a.stdout.decode(),'stderr':a.stderr.decode()}
 (stage/(n+'.json')).write_text(json.dumps(report,separators=(',',':'))+'\n')
 assert a.returncode==0 and not a.stderr,report
 diagnostics=[json.loads(q) for q in a.stdout.splitlines() if q]
 assert all(q['severity']=='information' for q in diagnostics),report
 if expected is not None:
  expected={f"'{k}' depends on axioms: [propext, Classical.choice, Quot.sound]" for k in expected}
  assert expected=={q['data'] for q in diagnostics},report
 return report['elapsed']
for module,blob in [('E19Packed','cd031020d0f3f417903233c0c3490f15862e4e81'),('E19FastPacked','fe5206826f9c9dbe62014d9a6aba09a97bf69627')]:
 source=(helpers/(module+'.lean')).read_bytes()
 assert hashlib.sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()==blob
 (stage/(module+'.lean')).write_bytes(source)
 cached=os.environ.get('E19_CHECKED_HELPER_DIR')
 if cached:
  pinned={'E19Packed':'9d436dfec40a9f076190cf526e0acace6b80b6d28a294a717150c905dd129a1e',
          'E19FastPacked':'bdc6e396c3d0e3bc9ae290111da12526b82699677bd3742875b2f5962d6b1b32'}
  data=(Path(cached)/(module+'.olean')).read_bytes()
  assert hashlib.sha256(data).hexdigest()==pinned[module]
  (stage/(module+'.olean')).write_bytes(data)
  (stage/(module+'-import.json')).write_text(json.dumps({'source_git_blob':blob,
   'imported_original_olean_sha256':pinned[module],'origin':'W9061618 native v4.33.1 packed-color proofs'})+'\n')
 else:checked(module)
data=(root/'sharp-colorings.tsv.gz').read_bytes()
assert hashlib.sha256(data).hexdigest()=='c693303ee64e2a74dcce5390bc8d426e499ce4df3a8335801529a3591f5bb9ff'
allrows=gzip.decompress(data).decode().splitlines();assert len(allrows)==19748
lo=limit*shard//shards;hi=limit*(shard+1)//shards
total={'lower_index':lo,'upper_index_exclusive':hi,'rows':[],'limits':{},'line_count':0}
for start in range(lo,hi,64):
 stop=min(start+64,hi);name=f'E19SharpRows{start:05d}'
 source=['import E19FastPacked','namespace E19Packed.FullSupport','set_option maxRecDepth 100000','set_option maxHeartbeats 0']
 grouped={11:[],12:[]}
 for index in range(start,stop):
  masks,k,digits=allrows[index].split();ms=list(map(int,masks.split(',')));bound=int(k)
  keys=ms+[1<<a|1<<b for a in range(13) for b in range(a) if all(((1<<a|1<<b)&m)!=(1<<a|1<<b) for m in ms)]
  assert len(keys)==len(digits)
  color=dict(zip(sorted(keys),[int(c,16) for c in digits]))
  assert max(color.values())<bound
  packed=sum(color[m]<<(4*j) for j,m in enumerate(keys))
  grouped[bound].append('(['+masks+'],'+hex(packed)+')')
  total['line_count']+=len(keys);total['limits'][bound]=total['limits'].get(bound,0)+1
 expected=[]
 for bound,rows in grouped.items():
  for j in range(0,len(rows),16):
   block=f'rows{start}_{bound}_{j}';expected.append('E19Packed.FullSupport.'+block+'_valid')
   source += [f'def {block} : List (List Nat × Nat) := [',',\n'.join(rows[j:j+16])+']',
     f'theorem {block}_valid : {block}.all (good {bound}) = true := Fast.all_good {bound} {block} (by decide +kernel)',
     f'#print axioms {block}_valid']
 source.append('end E19Packed.FullSupport')
 f=stage/(name+'.lean');f.write_text('\n'.join(source)+'\n')
 t=checked(name,expected)
 print(f'Rows {start}..{stop} checked, {t:.2f}s',flush=True)
 total['rows'].append([start,stop,hashlib.sha256(f.read_bytes()).hexdigest()])
 (stage/'coverage.json').write_text(json.dumps(total,separators=(',',':'))+'\n')
 for suffix in ['.olean','.lean']:(stage/(name+suffix)).unlink()
print(json.dumps({k:v for k,v in total.items() if k!='rows'}),flush=True)
