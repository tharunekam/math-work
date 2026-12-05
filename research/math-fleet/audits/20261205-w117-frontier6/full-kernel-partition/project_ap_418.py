"""Replay the 418 authenticated AP-only exclusions on every source-bound historical frontier-6 child."""
from pathlib import Path
import gzip,hashlib,json,os,struct,subprocess,tempfile,time
D=Path(__file__).resolve().parent;R=D.parent;prior=R/'strengthened/pruning';sha=lambda b:hashlib.sha256(b).hexdigest()
record=json.loads((D/'44-source-units.json').read_bytes());folder=D/'strongest/hitting/complete-shifts';family=json.loads((folder/'family.json').read_bytes());cuts=[r['positive_cells'] for r in family['rows']];assert len(cuts)==418 and sha((folder/'family.cnf').read_bytes())=='ff972313ba25e3da1ffd64d31a6bfe1157883c08f6f9e1bd007b9af3f493fb1a'
cnf=R/'input/inputs/formula.cnf';assert sha(cnf.read_bytes())==record['original_formula_sha256']
setup=(prior/'bench_incremental.py').read_text();snippet=setup[setup.index("native=(R/'original_tree.cpp')"):setup.index('refs=[]')];ns={'R':R,'D':prior};exec(snippet,ns);cpp=ns['native']
assert cpp.count('if(v>=0||v < -278)')==1
cpp=cpp.replace('if(v>=0||v < -278)','if(v==0||v < -278||v>278)')
cpp=cpp.replace('        replacement.push_back(0);','''        if(i>first[i]) {
            static std::ofstream deltas(std::getenv("W117_CHANGED_SUBTREES"));
            if(!deltas)throw std::runtime_error("open delta fails");
            deltas << first[i] << " " << i+1 << "\\n";
        }
        replacement.push_back(0);''')
target=folder/'full-projection';target.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory() as t:
 t=Path(t);s=t/'unit_project.cpp';s.write_text(cpp);p=t/'project'
 subprocess.run(['g++','-O3','-std=c++20',str(s),'-o',str(p)],check=True)
 learnt=''.join(' '.join(str(-i) for i in g)+'\n' for g in cuts);clauses=t/'learned';clauses.write_text(learnt)
 cases=sorted((R/'complete-checked').glob('r?????-verified.json'),key=lambda f:json.loads(f.read_bytes())['operations'])
 assert len(cases)==32;allrows={}
 for case in cases:
  src=json.loads(case.read_bytes());tag=src['path'];dest=target/(tag+'.json')
  if dest.is_file():
   try:old=json.loads(dest.read_bytes())
   except (ValueError,OSError):old={}
   if old.get('checker_sha256')==sha(cpp.encode()) and old.get('cut_list_sha256')==sha(learnt.encode()):allrows[tag]=old;continue
  incoming=gzip.decompress((R/'complete-checked'/(tag+'.ptree.gz')).read_bytes());assert sha(incoming)==src['raw_tree_sha256']
  orig=t/'original';out=t/'new';diff=t/'changes';orig.write_bytes(incoming);diff.write_text('');st=time.monotonic()
  result=subprocess.run([str(p),str(cnf),str(orig),str(clauses),str(out),*map(str,src['guard'])],env=dict(os.environ,W117_CHANGED_SUBTREES=str(diff)),text=True,capture_output=True,check=True)
  got=json.loads(result.stdout);data=out.read_bytes();assert got['retained_operations']*2==len(data)
  runs=list(map(lambda l:list(map(int,l.split())),diff.read_text().splitlines()));at=0;pieces=[]
  for a,b in sorted(runs):
   assert a>=at and a+1<b and incoming[2*(b-1):2*b]!=b'\0\0';pieces.extend((incoming[2*at:2*a],b'\0\0'));at=b
  pieces.append(incoming[2*at:]);recreated=b''.join(pieces);assert data==recreated
  assert len(runs)==len(set(map(tuple,runs)))
  got.update(source_raw_sha256=sha(incoming),output_raw_sha256=sha(data),checker_sha256=sha(cpp.encode()),cut_list_sha256=sha(learnt.encode()),source_formula_sha256=sha(cnf.read_bytes()),signed_guard=src['guard'],delta_ranges=runs,elapsed=round(time.monotonic()-st,3))
  temp=dest.with_suffix('.writing');temp.write_text(json.dumps(got,separators=(',',':'))+'\n');temp.replace(dest);allrows[tag]=got
  print(tag,got['saved_original_terminals'],len(runs),flush=True)
 summary=dict(all_native_child_count=len(allrows),cut_count=len(cuts),source_AP_witnesses=len(family['witnesses']),original_operations=31+sum(x['original_operations'] for x in allrows.values()),reduced_operations=31+sum(x['retained_operations'] for x in allrows.values()),saved_original_leaves=sum(x['saved_original_terminals'] for x in allrows.values()),replaced_source_subtrees=sum(len(x['delta_ranges']) for x in allrows.values()),source_sha256=record['whole_original_postfix_sha256'],delta_receipts={k:sha((target/(k+'.json')).read_bytes()) for k in sorted(allrows)})
 assert summary['original_operations']==8400253 and summary['original_operations']-summary['reduced_operations']==2*summary['saved_original_leaves']
 (target/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(summary['reduced_operations'],summary['saved_original_leaves'])

