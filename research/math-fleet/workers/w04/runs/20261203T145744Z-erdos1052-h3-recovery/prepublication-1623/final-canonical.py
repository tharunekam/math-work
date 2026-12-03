from pathlib import Path
import json,datetime,tempfile,subprocess,os
from native_read import tree_fetch, git
p=Path(__file__).resolve().parent;prior=p.parent/'prepublication-audit';c=json.loads((p.parent/'local-candidate-v2/candidate.json').read_bytes());m=json.loads((p.parent/'local-candidate-v2/inputs.json').read_bytes());old=json.loads((prior/'canonical-present-tip.json').read_bytes());head=subprocess.run(['git','-c','credential.helper=','ls-remote','https://github.com/lefttosolve2/open-math-agents.git','refs/heads/main'],check=True,capture_output=True,text=True,timeout=40,env=dict(os.environ,GIT_TERMINAL_PROMPT='0')).stdout.split()[0]
with tempfile.TemporaryDirectory(prefix='w04-current-canon-1623-') as t:
 repo=Path(t);git(repo,'init','--quiet','--bare');(repo/'objects/info/alternates').write_text(str((p.parent/'local-candidate-v2/checkout/.git/objects').resolve())+'\n')
 pack=tree_fetch(repo,'lefttosolve2/open-math-agents',head)
 def collection(h,paths):
  d={}
  for x in git(repo,'ls-tree','-r','-z',h,'--',*paths).stdout.split(b'\0'):
   if x:
    meta,n=x.split(b'\t',1);mode,kind,oid=meta.decode().split();d[n.decode()]=(mode,oid)
  return d
 allpaths=collection(head,['tools','data','proofs','reductions']);basepaths=collection(c['parent'],['proofs','reductions']);canoninputs={v['path']:(v['mode'],v['git_blob']) for v in m['files'] if v['path']!=c['path']};delta={n:[inp,allpaths.get(n)] for n,inp in canoninputs.items() if inp!=allpaths.get(n)};extra=[n for n in allpaths if n.startswith(('data/','tools/')) and n not in canoninputs];anc=list(old['ancestor_proof_entries']);rt=anc[-1];target=anc[0]
 ff=lambda d:{n:v for n,v in d.items() if n.startswith(('proofs/'+rt+'.','reductions/'+rt+'.'))}
 before,after=ff(basepaths),ff(allpaths);fd={k:[before.get(k),after.get(k)] for k in set(before)|set(after) if before.get(k)!=after.get(k)}
 out={'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'canonical':head,'pack_sha256':pack,'candidate':c['head'],'candidate_parent':c['parent'],'candidate_parent_tree':c['parent_tree'],'canonical_input_count':len(canoninputs),'changed_inputs':delta,'new_tools_or_data':extra,'proof_path_blobs':{n:allpaths.get('proofs/'+n+'.lean') for n in anc},'exact_or_child_reductions':[n for n in allpaths if n.startswith('reductions/'+target+'.')],'child_proofs':[n for n in allpaths if n.startswith('proofs/'+target+'.') and n!=c['path']],'prerequisite_blobs':{n:allpaths[n][1] for n in c['registered']},'all_canonical_family_entries':len(after),'family_delta_from_actual_C2_base':fd}
 (p/'final-canonical.json').write_text(json.dumps(out,indent=2)+'\n');print(head,len(canoninputs),delta,extra,len(fd),flush=True)
