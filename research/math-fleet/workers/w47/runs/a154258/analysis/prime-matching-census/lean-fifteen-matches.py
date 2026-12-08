from pathlib import Path
from math import isqrt
from functools import lru_cache
import subprocess,hashlib,json,time
root=Path(__file__).resolve().parent; out=root/'out'/'fifteen-lean';out.mkdir(exist_ok=True)
work=Path('/dev/shm/w47-619c7e5ce9e8-matching-lean')
def write(n,s):
    (work/(n+'.lean')).write_bytes(s.encode());(out/(n+'.lean')).write_bytes(s.encode())
def sha(data):return hashlib.sha256(data).hexdigest()
def compile(n):
    receipt=out/(n+'.json'); ole=work/'official-oleans'/(n+'.olean')
    if receipt.exists() and ole.exists():
        prior=json.loads(receipt.read_bytes())
        if prior.get('exit')==0 and prior.get('source_sha256')==sha((work/(n+'.lean')).read_bytes()) and prior.get('olean_sha256')==sha(ole.read_bytes()):return
    cmd=['bash',str((root.parent/'release-e142/official-lean-run').resolve()),'-DwarningAsError=true','-o',str(work/'official-oleans'/(n+'.olean')),n+'.lean']
    at=time.monotonic();r=subprocess.run(cmd,cwd=work,capture_output=True)
    rec={'command':cmd,'cwd':str(work),'exit':r.returncode,'stdout':r.stdout.decode(),'stderr':r.stderr.decode(),'seconds':time.monotonic()-at,
         'source_sha256':sha((work/(n+'.lean')).read_bytes())}
    if r.returncode==0:rec['olean_sha256']=sha((work/'official-oleans'/(n+'.olean')).read_bytes())
    (out/(n+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
    print(n,r.returncode,rec['stdout'][-300:],rec['stderr'][-100:],flush=True)
    if r.returncode:raise RuntimeError(n)
n=976102;f=[0,1]
while f[-1]<=n:f.append(f[-1]+f[-2])
def primal(x):return x>=3 and x%2 and all(x%d for d in range(3,isqrt(x)+1,2))
canon={}
for i in range(2,len(f)):
    for j in range(2,len(f)):
        v=f[i]+f[j]**2
        if v>n-3:break
        if f[i]%2 or f[j]%2:canon.setdefault(v,(i,j))
adj={}
for v,(i,j) in sorted(canon.items()):
    if primal(n-v):adj.setdefault(i,[]).append(j)
mate={}
def augment(i,seen):
    for j in adj[i]:
        if j in seen:continue
        seen.add(j)
        if j not in mate or augment(mate[j],seen):mate[j]=i;return True
    return False
for i in sorted(adj):augment(i,set())
w=[(n-f[i]-f[j]**2,i,j) for j,i in sorted(mate.items())];assert len(w)==15
assert all(len({tr[pos] for tr in w})==15 for pos in range(3))
(out/'witnesses.json').write_text(json.dumps(w)+'\n')
header='module\nprelude\npublic import MatchFactor\n\n@[expose] public section\nnamespace A154258.PrimeMatching\n'
def join(items):
    if len(items)==1:return items[0]
    k=len(items)//2
    return '(exclude_join '+join(items[:k])+' '+join(items[k:])+')'
write('MatchFactor',(work/'MatchFactor.lean').read_text());compile('MatchFactor')
mods=[]
for p,i,j in w:
    k=isqrt(p);name=f'MatchP{p}';mods.append(name);s=header;blocks=[]
    for a in range(2,k+1,32):
        end=min(a+32,k+1);node=f'p{p}b{a}'
        s+=f'theorem {node} : Excludes {p} {a} {end} := checked_range {p} {a} {end-a} (by decide +kernel)\n'
        blocks.append(node)
    s+=f'theorem p{p} : PrimeFactorProperty {p} := prime_of_trial (k:={k}) (by decide) (by decide) '+join(blocks)+'\n'
    write(name,s+'end A154258.PrimeMatching\n')
    try: compile(name)
    except RuntimeError:
        pieces=s[len(header):].splitlines();assert pieces[-1].startswith('theorem p'+str(p)+' :')
        chunks=[]
        for k in range(0,len(pieces)-1,4):
            part=name+'Range'+str(k);chunks.append(part)
            write(part,header+'\n'.join(pieces[k:min(k+4,len(pieces)-1)])+'\nend A154258.PrimeMatching\n')
            compile(part)
        h=header.replace('public import MatchFactor','\n'.join('public import '+q for q in chunks))
        write(name,h+pieces[-1]+'\nend A154258.PrimeMatching\n');compile(name)
s=header.replace('public import MatchFactor','\n'.join('public import '+m for m in mods))
s+='def fifteen : List Representation := ['+', '.join('⟨'+', '.join(map(str,x))+'⟩' for x in w)+']\n'
s+='''def PrimeList : List Representation → Prop
  | [] => True
  | w::ws => PrimeFactorProperty w.prime ∧ PrimeList ws

theorem prime_mem {ws : List Representation} (pr : PrimeList ws) (w : Representation)
    (h : w ∈ ws) : PrimeFactorProperty w.prime := by
  induction ws with
  | nil => cases h
  | cons a tail ih =>
    obtain ⟨first,rest⟩ := pr
    rcases List.mem_cons.mp h with eq | mem
    · exact eq ▸ first
    · exact ih rest mem
'''
s+='theorem prime_fifteen : PrimeList fifteen := ⟨'+', '.join('p'+str(x[0]) for x in w)+', True.intro⟩\n'
s+='''theorem fifteen_matching_976102 :
    fifteen.length=15 ∧ fifteen.Pairwise Disjoint ∧
    ∀ w ∈ fifteen, PrimeFactorProperty w.prime ∧ Arithmetic 976102 w := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  have checked : fifteen.all (arithmeticTest 976102)=true := by decide +kernel
  intro w hw
  refine ⟨prime_mem prime_fifteen w hw, ?_⟩
  unfold Arithmetic
  exact of_decide_eq_true (List.all_eq_true.mp checked w hw)

#print axioms fifteen_matching_976102
end A154258.PrimeMatching
'''
write('FifteenMatching',s);compile('FifteenMatching')
