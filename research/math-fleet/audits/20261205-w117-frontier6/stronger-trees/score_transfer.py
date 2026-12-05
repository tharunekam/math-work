"""Locate precisely which genuine frozen terminals would need refinements for one fewer guard."""
from pathlib import Path
import gzip,hashlib,json,subprocess,tempfile
D=Path(__file__).resolve().parent;R=D.parent
s=(R/'checked_tree.cpp').read_text()
assert hashlib.sha256(s.encode()).hexdigest()=='060f7a9261e09828764f53b7fb061bed1206f3c642a3b0ecb27e7388b4580d33'
from_text='if(!conflict&&q==queue.size())fail("unclosed terminal under original propagation");'
assert s.count(from_text)==1
to_text='if(!conflict&&q==queue.size()){std::cerr<<"open:";for(int x:branch)std::cerr<<" "<<x;std::cerr<<"\\n";return;}'
s=s.replace(from_text,to_text.replace('std::cerr<<"open:"','++missed;std::cerr<<"open:"')).replace('leaves = 0,branches','missed = 0,leaves = 0,branches').replace('leaves!=branches+1||ops.size()!=leaves+branches','leaves+missed!=branches+1||ops.size()!=leaves+missed+branches').replace('verified','count_only')
with tempfile.TemporaryDirectory() as temp:
 t=Path(temp);fp=t/'count.cpp';fp.write_text(s);exe=t/'count';subprocess.run(['g++','-std=c++20','-O2',str(fp),'-o',str(exe)],check=True)
 audit={}
 for case,trial in json.loads((D/'subset-trials.json').read_bytes()).items():
  raw=gzip.decompress((R/'complete-checked'/(case+'.ptree.gz')).read_bytes());assert hashlib.sha256(raw).hexdigest()==trial['fixed_tree_sha256'];tape=t/'tape';tape.write_bytes(raw)
  core=trial['minimum_for_original_guard_reconstruction'];out=[]
  for drop in core:
   g=[v for v in core if v!=drop];r=subprocess.run([str(exe),str(R/'input/inputs/formula.cnf'),str(tape),*map(str,g)],capture_output=True,text=True)
   assert r.returncode==0,(r.returncode,r.stderr[-900:])
   missed=[list(map(int,l.removeprefix('open:').split())) for l in r.stderr.splitlines()];stat=json.loads(r.stdout)
   pr=json.loads((R/'complete-checked'/(case+'-verified.json')).read_bytes());assert stat['unit_conflicts']+len(missed)==pr['unit_conflicts']
   out.append(dict(dropped=drop,remaining_guard=g,closed=stat['unit_conflicts'],open=len(missed),first_open=missed[:3],verifier=stat))
   d=D/case;d.mkdir(exist_ok=True);(d/(str(drop)+'.open.json')).write_text(json.dumps(missed)+'\n')
  audit[case]=sorted(out,key=lambda e:e['open']);print(case,[(x['dropped'],x['open']) for x in audit[case]],flush=True)
  (D/'single-deletion-counts.json').write_text(json.dumps(audit,indent=2)+'\n')
