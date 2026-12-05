"""Replay fixed original branches with incremental Boolean propagation and separately authenticated learned rows."""
from pathlib import Path
import gzip,hashlib,json,os,subprocess,sys,tempfile,time
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
formula=R/'input/inputs/formula.cnf';assert sha(formula.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
full=R/'whole-verified/frontier6.ptree.gz';assert sha(full.read_bytes())=='5c4aba51c691a39350de2dd7054ee2f69e61af424aebbfd92caf8ae70cc0c344'
parent=json.loads((R/'extraction/generalized-original-guards.json').read_bytes())[0]['original']
native=(R/'original_tree.cpp').read_text().split('int main(int argc,char **argv)')[0];assert native.count('    explicit Search(')==1
native=native.replace('    explicit Search(', (D/'incremental.cpp.fragment').read_text()+'\n    explicit Search(')
native+='''int main(int argc,char** argv) {
 if(argc<5)return 2;
 std::ifstream cnf(argv[1]),tape(argv[2],std::ios::binary),learn(argv[3]);std::ofstream out(argv[4],std::ios::binary);
 if(!cnf||!tape||!learn||!out)return 3;
 Search s(0);s.input(cnf);s.proof_input(tape);s.derived(learn);
 std::vector<int> g;for(int i=5;i<argc;++i)g.push_back(std::stoi(argv[i]));s.prune(g,out);
}
'''
refs=[]
for n in ['source-pattern-probes.json','source-pattern-probes-extended.json']:
 for row in json.loads((D/n).read_bytes()):
  if row['result']['complete']:
   assert row['verification']['verified'] and row['guard']==parent+row['extra']
   assert sha((D/row['packed']).read_bytes())==row['packed_sha256'];refs.append(row)
old=json.loads((R/'short-blockers/minimal-exclusions.json').read_bytes())
for x in old:assert x['verified'] and x['base_guard']==parent
families={'source':[],'small':[list(r['extra']) for r in refs],'all':[list(r['extra']) for r in refs]+[r['query'] for r in old]}
with tempfile.TemporaryDirectory() as temp:
 t=Path(temp);cpp=t/'inc.cpp';cpp.write_text(native);exe=t/'inc';subprocess.run(['g++','-std=c++20','-O3',str(cpp),'-o',str(exe)],check=True)
 tree=t/'tree';tree.write_bytes(gzip.decompress(full.read_bytes()))
 if sys.argv[1:2]==['--children']:
  target=D/'incremental-children';target.mkdir(exist_ok=True)
  cases=sorted((R/'complete-checked').glob('r?????-verified.json'),key=lambda p:json.loads(p.read_bytes())['operations'])
  assert len(cases)==32
  for jp in cases:
   meta=json.loads(jp.read_bytes());case=jp.name.replace('-verified.json','')
   pack=R/'complete-checked'/(case+'.ptree.gz');piece=gzip.decompress(pack.read_bytes());assert sha(piece)==meta['raw_tree_sha256']
   (t/'child').write_bytes(piece);g=meta['guard'];assert set(parent)<=set(g)
   recfile=target/(case+'.json');complete=json.loads(recfile.read_bytes()) if recfile.exists() else {}
   for channel in sys.argv[2:]:
    if channel in complete:continue
    qs=families[channel];(t/'learn').write_text(''.join(' '.join(str(-v) for v in q)+'\n' for q in qs));out=t/'proj'
    start=time.monotonic();proc=subprocess.run([str(exe),str(formula),str(t/'child'),str(t/'learn'),str(out),*map(str,g)],capture_output=True,text=True)
    if proc.returncode:raise ValueError((case,channel,proc.returncode,proc.stderr))
    info=json.loads(proc.stdout);pr=out.read_bytes();assert len(pr)==2*info['retained_operations']
    info.update(signed_guard=g,source_sha256=sha(formula.read_bytes()),source_tree_sha256=sha(piece),pruned_sha256=sha(pr),method_sha256=sha(native.encode()),elapsed=round(time.monotonic()-start,3),source_only=(channel=='source'),extras=qs)
    if channel!='source' and info['saved_original_terminals']>0:
     zg=gzip.compress(pr,mtime=0);(target/(case+'-'+channel+'.ptree.gz')).write_bytes(zg);info['pruned_gz_sha256']=sha(zg)
    complete[channel]=info;recfile.write_text(json.dumps(complete,indent=2)+'\n')
   print(case,[(k,v['original_operations'],v['retained_operations']) for k,v in complete.items()],flush=True)
  sys.exit()
 for name in sys.argv[1:]:
  qs=families[name];(t/'learn').write_text(''.join(' '.join(str(-v) for v in q)+'\n' for q in qs))
  start=time.monotonic();out=t/'result';proc=subprocess.run([str(exe),str(formula),str(tree),str(t/'learn'),str(out),*map(str,parent)],capture_output=True,text=True,check=True)
  info=json.loads(proc.stdout);raw=out.read_bytes();assert len(raw)==2*info['retained_operations']
  info.update(assumed_subpatterns=qs,signed_guard=parent,source_sha256=sha(formula.read_bytes()),pruned_raw_sha256=sha(raw),method_sha256=sha(native.encode()),elapsed=round(time.monotonic()-start,3),standalone_original=(name=='source'))
  (D/(name+'-incremental.json')).write_text(json.dumps(info,indent=2)+'\n')
  if name!='source' and info['saved_original_terminals']>100000:
   compressed=gzip.compress(raw,mtime=0);(D/(name+'-incremental.ptree.gz')).write_bytes(compressed)
  print(name,info['retained_operations'],info['saved_original_terminals'],info['elapsed'],flush=True)
