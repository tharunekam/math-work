"""Generate canonical W138 case reducers (2–4 hypotheses each) and exact semantic adapters."""
from pathlib import Path
import re,json,sys,subprocess,hashlib,shutil
P=Path
def hashb(b):return hashlib.sha256(b).hexdigest()
def hashf(p):return hashb(p.read_bytes())
def rawtag(tag):return [int(c,16) for c in tag[:3]]+[tag[3]=='1']
def trpin(t):return 'g '+' '.join(map(str,t[:3]))+' = '+str(t[3]).lower()
def card(t):return 1 if 'cut' not in t else sum(map(card,t['children']))
def frontier(t):
 xs=t['children'][:]
 while len(xs)<4 and any('cut' in a for a in xs):
  ix=max(range(len(xs)),key=lambda i:card(xs[i]));xs[ix:ix+1]=xs[ix]['children']
 return xs
def checked(f,m,n):
 p=f/n;s=p.read_bytes();assert hashb(s)==m['sha256'][n];return s.decode()
def gen(tree,folder,leaf,out):
 mf=json.loads((folder/'manifest.json').read_text());sel=next(r for r in mf['leaves'] if r['hypothesis']==leaf)
 src=checked(folder,mf,mf['reduction']);adapter=checked(folder,mf,sel['bridge'])
 oldpins=sel['pins'];oldn=len(oldpins);assert [rawtag(s) for s in tree['pins'].split('+')]==oldpins
 block=re.search(r'(?ms)^def '+leaf+r' : Prop :=\n(.*?)\n\n(?=def H\d+ : Prop|theorem main :)',src)
 end='  joined 4 4 ∨ joined 5 3';assert block and block[1].endswith(end);prefix=block[1][:-len(end)]
 oldtarget=P(mf['reduction']).stem+'.'+leaf;key=oldtarget+'.R1';ns='OMA.R_'+key.replace('.','_')
 cut=frontier(tree);assert 2<=len(cut)<=4
 top=out/'workspace'/key;top.mkdir(exist_ok=True,parents=True)
 rows=['import '+sel['module_import'],'',f'/-! Split the remaining orientations at {oldtarget} along the measured finite case tree. -/','','namespace '+ns,'']
 file='reductions/'+key+'.lean'
 m={'upstream_base':mf['upstream_base'],'canonical_parent':oldtarget,'reduction':file,'sha256':{},'leaves':[]}
 leafmap={x['pins']:i+1 for i,x in enumerate(cut)}
 for i,x in enumerate(cut,1):
  allp=[rawtag(s) for s in x['pins'].split('+')];newp=allp[oldn:];assert allp[:oldn]==oldpins
  desc=''.join('  ('+trpin(q)+') →\n' for q in newp)
  rows.extend([f'def H{i} : Prop :=',prefix+desc+end,''])
  parent_type=sel['type'];newtype=ns+'.H'+str(i)
  arity=len(allp);extras=' '.join('p'+str(k) for k in range(oldn,arity));olds=''.join(' p'+str(k) for k in range(oldn))
  fragment=adapter
  changes=[(' → Outcome g)',''.join(' → '+trpin(q) for q in newp)+' → Outcome g)'),(parent_type+' := by', newtype+' := by'),('hbase hbranch'+olds+'\n','hbase hbranch'+olds+' '+extras+'\n'),('h7_10_11 h579'+olds+' with h | h | h | h','h7_10_11 h579'+olds+' '+extras+' with h | h | h | h')]
  for a,b in changes:assert fragment.count(a)==1,(a,fragment.count(a));fragment=fragment.replace(a,b)
  bf=f'bridges/H{i}.lean';(top/'bridges').mkdir(exist_ok=True);(top/bf).write_text(fragment);m['sha256'][bf]=hashf(top/bf)
  r={'hypothesis':'H'+str(i),'pins':allp,'type':newtype,'module_import':'OMAReductions.R_'+key.replace('.','_'),'proof_path':f'proofs/{key}.H{i}.lean','bridge':bf};m['leaves'].append(r)
  if 'children' not in x:
   d=P('verified-extra')/(x['pins']+'-'+str(x['seed']));base=(d/'Core.lean').read_text();base='import '+r['module_import']+'\n'+base.split('\n',1)[1]
   names=['q'+str(k) for k in range(7+arity)];tail=f'\ntheorem OMA.solution : {newtype} := by\n  apply W138LeafBridge.semanticToLeaf\n  intro h hp '+' '.join(names)+'\n  apply W93Geom.finiteOutcome h hp\n  intro u hu\n  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu\n  rcases hu with '+' | '.join('rfl' for _ in names)+' <;>\n    first | '+' | '.join('exact '+s for s in names)+'\n'
   f=out/r['proof_path'];f.parent.mkdir(exist_ok=True);f.write_text(base+'\n'+fragment+tail)
   assert f.stat().st_size<=524288 and Path(d/'receipt.json').is_file()
 olds=' '.join(['hp','noT5','hasF5','noF6','base','branch']+['p'+str(k) for k in range(oldn)])
 rows+=['theorem main : '+' → '.join('H'+str(i) for i in range(1,len(cut)+1))+' → '+sel['type']+' := by','  intro '+' '.join('h'+str(i) for i in range(1,len(cut)+1))+' g','  dsimp only','  intro '+olds]
 def branch(x,lvl,pins):
  if x['pins'] in leafmap:return ['exact h'+str(leafmap[x['pins']])+' g '+olds+''.join(' '+q for q in pins)]
  v='p'+str(oldn+lvl);g='g '+' '.join(str(int(c,16)) for c in x['cut']);ans=['cases '+v+' : '+g]
  for ch in x['children']:
   a=branch(ch,lvl+1,pins+[v]);ans.extend(['· '+a[0]]+['  '+s for s in a[1:]])
  return ans
 rows+=['  '+s for s in branch(tree,0,[])]+['','end '+ns,''];red=top/file;red.parent.mkdir(exist_ok=True);red.write_text('\n'.join(rows));m['sha256'][file]=hashf(red);(top/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
 (out/'reductions').mkdir(exist_ok=True);shutil.copyfile(red,out/file)
 for i,x in enumerate(cut,1):
  if 'children' in x:gen(x,top,'H'+str(i),out)
if __name__=='__main__':
 for tag,key,leaf in [('2341+abc1','TT','H4'),('2340+abc1+cde1','FTT','H2')]:
  if key not in sys.argv[1:]:continue
  parent=P('../w138-bridge-audit/documented')/('measured' if key=='TT' else 'ft');out=P('native-cases')/key;out.mkdir(parents=True,exist_ok=True)
  tree=json.loads((P('extra-leaves')/('FTT-release.json' if key=='FTT' else 'TREE-'+tag+'.json')).read_text());gen(tree,parent,leaf,out)
  canonical=out/'lint';canonical.mkdir(exist_ok=True)
  for name in ['tools','data']:
   x=canonical/name
   if not x.exists():x.symlink_to((P('../w72-check/upstream')/name).resolve())
  for name in ['reductions','proofs']:(canonical/name).mkdir(exist_ok=True)
  for p in P('lint/reductions').glob('*.lean'):shutil.copyfile(p,canonical/'reductions'/p.name)
  base=P('../w138-bridge-audit/documented');parents=[next((base/'measured/reductions').glob('*.lean'))]+([next((base/'ft/reductions').glob('*.lean'))] if key=='FTT' else [])
  for p in parents:shutil.copyfile(p,canonical/'reductions'/p.name)
  edit=sorted((out/'reductions').glob('*.lean'))+sorted((out/'proofs').glob('*.lean'));rows=[]
  for f in edit:shutil.copyfile(f,canonical/f.relative_to(out))
  for f in edit:
   rel=str(f.relative_to(out));r=subprocess.run(['python','-I','tools/lint.py',rel,'data/catalog.json'],cwd=canonical,capture_output=True,text=True)
   rows.append({'path':rel,'bytes':f.stat().st_size,'sha256':hashf(f),'exit':r.returncode,'stdout':r.stdout+r.stderr});print(key,rel.rsplit('H3.R2.H1.',1)[-1],f.stat().st_size,r.returncode,flush=True)
  (out/'LINT.json').write_text(json.dumps(rows,indent=2)+'\n');assert all(r['exit']==0 for r in rows)
