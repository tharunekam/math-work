from pathlib import Path
import concurrent.futures,datetime,json,os,subprocess,urllib.parse,urllib.request
p=Path(__file__).resolve().parent;c=json.loads((p.parent/'candidate.json').read_bytes());ad=json.loads((p/'advertised-heads.json').read_bytes());repo=Path((p/'temporary-bare-path.txt').read_text().strip());t=c['path'][7:-5];orig=json.load(open('w04-recovery-audit/Erdos1052-108944-ready-audit.json'));anc=orig['exact_and_ancestors']['ancestors'];remote='https://github.com/lefttosolve2/open-math-agents.git';env=dict(os.environ,GIT_NO_LAZY_FETCH='1')
def git(*args,data=None,check=True,timeout=120):
 return subprocess.run(['git','-c','gc.auto=0','-c','maintenance.auto=false','-C',str(repo),*args],input=data,text=True,capture_output=True,timeout=timeout,check=check,env=env)
def fetch(oids,depth,fil):
 if not oids:return
 cmd=['fetch','--no-tags','--no-write-fetch-head','--filter='+fil]
 if depth:cmd.append('--depth=1')
 git(*cmd,'--stdin',remote,data='\n'.join(sorted(set(oids)))+'\n')
def missing(oids,type_):
 out=git('cat-file','--batch-check=%(objectname) %(objecttype)',data='\n'.join(set(oids))+'\n').stdout
 return [z.split()[0] for z in out.splitlines() if not z.endswith(' '+type_)]
# A shallow tip with trees makes all canonical field comparisons independent of PR search.
fetch([ad['canonical']],True,'blob:none');head=ad['canonical'];canon=git('ls-tree','-r',head,'--','proofs','reductions','tools','data').stdout
d={l.split('\t')[1]:(l.split()[0],l.split()[2]) for l in canon.splitlines()}; expected=json.loads((p.parent/'inputs.json').read_bytes())['files']
changes={x['path']:{'checked_blob':x['git_blob'],'current':d.get(x['path'])} for x in expected if x['path']!=c['path'] and d.get(x['path'])!=(x['mode'],x['git_blob'])}
extra=[path for path in d if path.startswith(('tools/','data/')) and path not in {x['path'] for x in expected}]
all_ancestry={x:d.get('proofs/'+x+'.lean') for x in anc}; new_sub=[z for z in d if z.startswith('proofs/'+t+'.') or z.startswith('reductions/'+t+'.')]
old=git('ls-tree','-r',c['parent'],'--','proofs','reductions').stdout
filt=lambda s:{x.split('\t')[1]:x.split()[2] for x in s.splitlines() if '\tproofs/'+anc[-1]+'.' in x or '\treductions/'+anc[-1]+'.' in x}
before,after=filt(old),filt(canon);delta={n:[before.get(n),after.get(n)] for n in set(before)|set(after) if before.get(n)!=after.get(n)}
out={'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'canonical':head,'candidate_parent':c['parent'],'candidate':c['head'],'checked_file_count':len(expected),'compared_canonical_inputs_excluding_new_proof':len(expected)-1,'changed_or_missing_checked_inputs':changes,'added_stock_tools_or_data':extra,'ancestor_proof_entries':all_ancestry,'exact_or_descendant_entries':new_sub,'six_canonical_prerequisites':{k:d.get(k) for k in c['registered']},'canonical_entire_Erdos1052_family_before_count':len(before),'canonical_entire_Erdos1052_family_after_count':len(after),'entire_family_changed_paths':delta}
(p/'canonical-inspection.json').write_text(json.dumps(out,indent=2)+'\n');print('canonical compared:',len(expected)-1,'changed',len(changes),'extra',len(extra),'family',len(delta),flush=True)
# Inspect the proof-tree names for all named PRs and all updated PRs, even if their titles are generic.
heads={int(n):v for n,v in ad['heads'].items()}; fetch(missing(list(heads.values()),'commit'),True,'tree:0')
roots={n:git('rev-parse',s+'^{tree}').stdout.strip() for n,s in heads.items()}
fetch(missing(list(roots.values()),'tree'),False,'tree:0')
pft={}
for n,tree in roots.items():
 z=git('ls-tree',tree,'--','proofs').stdout.split();pft[n]=z[2] if len(z)>2 else None
fetch(missing([v for v in pft.values() if v],'tree'),False,'tree:0')
res={}
names=[a+'.lean' for a in anc]
for n,h in heads.items():
 pt=pft[n];hits=git('ls-tree',pt,'--',*names).stdout.splitlines() if pt else []
 res[n]={'head':h,'proofs_tree':pt,'matching_exact_or_ancestor_paths':hits}
(p/'PR-proof-tree-inspection.json').write_text(json.dumps({'inspected_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'heads':res,'missing_refs':ad['unadvertised']},indent=2)+'\n')
print('inspected PR trees',len(res),'any hits',[(n,v['matching_exact_or_ancestor_paths']) for n,v in res.items() if v['matching_exact_or_ancestor_paths']],flush=True)
