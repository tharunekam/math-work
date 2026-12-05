"""Compare the eight-red exclusion against exactly the AP rows alone, checking the actual solver witness."""
from pathlib import Path
import gzip,hashlib,json,subprocess,tempfile
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
record=json.loads((D/'eight-positive.json').read_bytes());g=record['guard'];src=(R/'input/inputs/formula.cnf').read_bytes();assert sha(src)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=[tuple(map(int,l.split()[:-1])) for l in src.decode().splitlines()[1:]][:21460]
expected=[tuple(-v for v in (a,a+d,a+2*d)) for d in range(1,139) for a in range(1,279-2*d)] + [tuple(a+k*d for k in range(17)) for d in range(1,18) for a in range(1,279-16*d)]
assert rows==expected
with tempfile.TemporaryDirectory() as td:
 td=Path(td);inp=td/'ap.cnf';raw=('p cnf 278 21460\n'+''.join(' '.join(map(str,(*r,0)))+'\n' for r in rows)).encode();inp.write_bytes(raw);x=D/'eight-ap.json'
 cpp=(R/'original_tree.cpp').read_text().replace('21602','21460');(td/'generate.cpp').write_text(cpp);p=td/'generate';subprocess.run(['g++','-O3','-std=c++20',str(td/'generate.cpp'),'-o',str(p)],check=True)
 chk=(R/'checked_tree.cpp').read_text().replace('21602','21460').replace('21603','21461');(td/'check.cpp').write_text(chk);c=td/'check';subprocess.run(['g++','-O3','-std=c++20',str(td/'check.cpp'),'-o',str(c)],check=True)
 orig=gzip.decompress((D/record['file']).read_bytes());assert sha(orig)==record['raw_sha256'];(td/'old').write_bytes(orig)
 def receipt(a):return dict(exit=a.returncode,stdout=a.stdout,stderr=a.stderr)
 import resource
 def nocore():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 fixed=subprocess.run([str(c),str(inp),str(td/'old'),*map(str,g)],capture_output=True,text=True,preexec_fn=nocore)
 rep=dict(guard=g,ap_sha256=sha(raw),ap_rows=len(rows),ap_source_verified=True,original_tape_on_ap=receipt(fixed))
 x.write_text(json.dumps(rep,indent=2)+'\n');print('same tape exit',fixed.returncode,flush=True)
 if fixed.returncode==0:print('existing witness valid for AP only',flush=True);raise SystemExit(0)
 out=td/'new';made=subprocess.run([str(p),str(inp),str(out),'400001',*map(str,g)],capture_output=True,text=True,check=False)
 result=json.loads(made.stdout);rep['new_search']=result
 if made.returncode==0:
  true=json.loads(subprocess.check_output([str(c),str(inp),str(out),*map(str,g)],text=True));assert true['verified']
  packed=gzip.compress(out.read_bytes(),6,mtime=0);(D/'eight-ap-proof.ptree.gz').write_bytes(packed)
  rep.update(ap_independent=true,ap_raw_tree_sha256=sha(out.read_bytes()),ap_tree_gzip_sha256=sha(packed))
 x.write_text(json.dumps(rep,indent=2)+'\n');print('AP search',result,flush=True)
