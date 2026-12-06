"""Check complete front 131 by exact catalogue coverage and six physical suffix proofs."""
from pathlib import Path
import sys,re,json,hashlib,subprocess,os,time,shutil
root=Path(__file__).resolve().parent
build,prior,lean=(Path(v).resolve() for v in sys.argv[1:4])
sys.path.insert(0,str(root.parent/'boundary'))
from masked_partition_project import prepare
from dense_prefix_forest import prefix_forest,lean_forest
from dense_scores import emit_scores
stock,version,caps,cap,_=prepare(build,prior,lean,'Fibre21','Erdos142Interval90.Fibre21.Checked')
words=[16293641531523,25089734553731,29487781064835,31651149361283,31686804320387,31719852060803]
state,tree,visits=prefix_forest(21,131,words,cap,caps,budget=38,terminal_cost=1)
assert visits==14743 and len(words)==6
def bootstrap():
    emit_scores('Fibre21Scores',caps,emit,'Fibre21')
    names=['PhysicalCapsCore','PhysicalCapsGenuine']+['PhysicalCaps'+str(w) for w in [31804531573431,32608170874599,*words]]+['PhysicalEight']
    for name in names:
        shutil.copyfile(root/'compact-checked'/(name+'.lean'),build/(name+'.lean'))
        stock.kernel(build,name)
ns='Erdos142Interval90.Fibre21.Checked'
prefix=['namespace '+ns,'open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped',
'open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation',
'open Erdos142Interval90.Fibre21','set_option maxRecDepth 65536','set_option maxHeartbeats 0']
ledger=build/'prefix131-kernel.json'
old={r['module']:r for r in json.loads(ledger.read_bytes())} if ledger.exists() else {}
results=[]
def emit(name,deps,body):
    lines=['import '+d for d in dict.fromkeys(deps)]+['']+prefix+['']+body+['end '+ns,'']
    src='\n'.join(lines)
    dest=build/(name+'.lean')
    prior=old.get(name)
    if prior and prior['exit_status']==0 and prior['sha256']==hashlib.sha256(src.encode()).hexdigest() and dest.is_file() and dest.read_text()==src and (build/(name+'.olean')).is_file():
        results.append(prior)
        return
    dest.write_text(src)
    args=[str(lean),'-j1','-o',name+'.olean',name+'.lean']
    start=time.time()
    with (build/(name+'.log')).open('w') as log:
        r=subprocess.run(args,env=os.environ|{'LEAN_PATH':str(build)},cwd=build,stdout=log,stderr=subprocess.STDOUT,timeout=1800)
    msg=(build/(name+'.log')).read_text()
    rec=dict(module=name,command=args,sha256=hashlib.sha256(src.encode()).hexdigest(),stdout=msg,exit_status=r.returncode,seconds=time.time()-start)
    results.append(rec)
    temp=ledger.with_suffix('.tmp')
    temp.write_text(json.dumps(results,indent=2))
    temp.replace(ledger)
    print(name,r.returncode,msg[:350],flush=True)
    if r.returncode or re.search(r'\b(?:warning|error):',msg):raise SystemExit(1)
bootstrap()
base='Compact131Base'
emit(base,['Fibre21Scores','PhysicalEight'],[f'def six131 : List Nat := {words}'])
decls=[]
final=lean_forest(state,tree,'six131.contains','local0131',decls)
names=[];per_file=12
label=re.compile(r'\btreelocal0131x(\d+)\b')
for first in range(0,len(decls),per_file):
    index=first//per_file
    lines=[line.removeprefix('private ') for line in decls[first:first+per_file]]
    imports=sorted(set(int(x)//per_file for line in lines for x in label.findall(line) if int(x)//per_file<index))
    name='Compact131Page'+f'{index:04}'
    emit(name,[base,*[names[k] for k in imports]],lines);names.append(name)
j,past,ban,need=state
finals=[f'theorem coverage131 : RangedCatalogue.Cover 45 12 21 131 132 six131 :=',
        f'  cover_key (needed := {need}) (blocked := {ban}) short_valid Front.rows (by decide) (by decide +kernel) (by decide +kernel) {final}',
        'theorem complete131 : Segment 131 132 := by','  intro s free size lo hi',
        '  have half : Free s 45 := by','    intro a d positive fits','    exact free a d positive (by omega)',
        '  have member := coverage131 s half size lo hi',
        '  simp only [six131,List.mem_cons,List.not_mem_nil,or_false] at member',
        '  have whole := count_append s 0 45 45','  rw [Nat.zero_add] at whole',
        '  rcases member with h | h | h | h | h | h']
for w in words:finals+=['  · have bound := Erdos142Interval90.PhysicalCaps.bound'+str(w)+' free h','    omega']
finals+=['#print axioms complete131']
emit('Compact131',[base,names[-1]],finals)

audit=stock.audit(build,'AuditCompact131',[('Compact131',ns+'.coverage131'),('Compact131',ns+'.complete131')])
assert len(names)==132
receipt=dict(compiler=version,worker=os.environ['GITHUB_SHA'],class_key=131,physical_masks=words,front_nodes=visits,modules=results,axioms=audit,exit_status=0)
(build/'complete-front131-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt),flush=True)
