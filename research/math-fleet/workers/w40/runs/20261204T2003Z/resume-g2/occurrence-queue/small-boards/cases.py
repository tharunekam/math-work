"""Recognize and prove the 71 non-direct reflected cases with at most 96 genuine geometric rows."""
from argparse import ArgumentParser
from pathlib import Path
import hashlib,json,sys,subprocess,os,time
HERE=Path(__file__).resolve().parent
RUN=HERE.parent.parent
CHECK=RUN/'reflection-candidate/check.py'
def main():
 p=ArgumentParser();p.add_argument('cnf',type=Path);p.add_argument('units',type=Path);p.add_argument('trees',type=Path);p.add_argument('cores',type=Path);p.add_argument('direct',type=Path);p.add_argument('lean',type=Path);p.add_argument('work',type=Path);p.add_argument('--generate',action='store_true');p.add_argument('--selected',type=Path);p.add_argument('--output',type=Path,default=HERE);a=p.parse_args()
 w=a.work.resolve();w.mkdir(exist_ok=True,parents=True)
 rows=[tuple(map(int,l.split()[:-1])) for l in a.cnf.read_text().splitlines() if l and l[0] not in 'pc']
 ass=a.units.read_text().splitlines();ts=a.trees.read_text().splitlines();cs=[list(map(int,l.split()[4:])) for l in a.cores.read_text().splitlines()]
 direct=[l.split()[2]=='closed' for l in a.direct.read_text().splitlines()]
 if a.selected:
  ix=json.loads(a.selected.read_bytes());assert len(set(ix))==len(ix) and all(not direct[i] for i in ix)
 else:
  ix=[j for j in range(len(cs)) if not direct[j] and len(cs[j])<=96];assert len(ix)==71 and sum(len(cs[j]) for j in ix)==5234
 raw=w/'exact-core.txt';raw.write_text(''.join(' '.join(map(str,ls))+'\n' for ls in cs))
 domain=lambda i: sorted({abs(v)-1 for j in cs[i] for v in rows[j]} | {abs(int(v))-1 for v in ass[i].split()[2:]}|{abs(int(v))-1 for v in ts[i].split()[4:] if int(v)})
 lits=lambda xs:','.join(map(str,xs))
 manifest=[]
 for i in ix:
  name=f'BoardCell{i}';temp=w/f'ReflectedBoard{i}.lean';src=w/(name+'.lean');r=a.output/'receipts'/(name+'.json');stat=w/f'analysis{i}.json';rec={'i':i,'rows':len(cs[i]),'pair':ass[i].split()[:2],'module':name}
  if not src.exists():
   args=[sys.executable,str(HERE.parent/'boards.py'),str(a.cnf),str(a.units),str(a.trees),str(raw),str(stat),'--index',str(i),'--lean',str(w)]
   subprocess.run(args,stdout=subprocess.DEVNULL,check=True)
   u,v=[int(s[1:]) for s in rec['pair']]
   src.write_text(temp.read_text().replace('import PCheck','import BoardLink')+f'''\nnamespace W40CheapBoards
open W40PairData W40Coloring W40Reflection W40ReflectBoard W40FullPairs
def domain{i} : Array Nat := #[{lits(domain(i))}]
def ids{i} : List Nat := [{lits(cs[i])}]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem alignment{i} : aligned domain{i} ReflectedBoard{i}.formula (cube {u}) (cube {v}) ids{i} = true := by decide +kernel
theorem target{i} {{h : Coloring}} (a : Holds h (cube {u})) (b : Holds (mirror h) (cube {v})) : Target h :=
  W40ReflectBoard.target domain{i} ReflectedBoard{i}.formula alignment{i} ReflectedBoard{i}.impossible a b
theorem indexed{i} {{h : Coloring}} (a : Holds h (cube (left (record {i})))) (b : Holds (mirror h) (cube (right (record {i})))) : Target h :=
  target{i} a b
end W40CheapBoards
#print axioms W40CheapBoards.indexed{i}
''')
  rec['source_sha256']=hashlib.sha256(src.read_bytes()).hexdigest();st=json.loads(stat.read_bytes());rec.update(terminals=st['terminals'],rounds=st['max_rounds']);manifest.append(rec)
  if a.generate:continue
  if r.exists() and (w/(name+'.olean')).exists() and json.loads(r.read_bytes())['exit']==0:continue
  args=[sys.executable,str(CHECK),str(a.lean),str(src),str(w),str(r),'--scope',f'Exact global pair index {i}, {rec["pair"]}: a terminal-parallel kernel refutation of {len(cs[i])} actual geometric rows, verified geometry and variable remapping, closed as W40CheapBoards.indexed{i}.']
  cmd=subprocess.run(args);print('cell',i,len(cs[i]),cmd.returncode,flush=True)
  # Continue proving the independent cells even if one particular job exhausts resources.
 (a.output/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
if __name__=='__main__':main()
