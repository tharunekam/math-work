"""Encode the first two coordinates, then recover the last from its ordinary lexicographic rank."""
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import os,sys,subprocess,json,time
from render import HERE
def lookup(name,values,width):
    blocks=[sum(v<<(width*j) for j,v in enumerate(values[k:k+64])) for k in range(0,len(values),64)]
    def tree(entries,off):
        if len(entries)==1:return hex(entries[0])
        cut=len(entries)//2
        return f'(if j < {64*(off+cut)} then {tree(entries[:cut],off)} else {tree(entries[cut:],off+cut)})'
    return f'def {name} (j : Nat) := ({tree(blocks,0)} >>> ({width}*(j%64))) &&& {(1<<width)-1}\n'
def generate():
    triples=list(combinations(range(16),3));pairs=list(combinations(range(16),2))
    s=lookup('triplePrefix',[16*a+b for a,b,c in triples],8)+lookup('pairPrefix',[a for a,b in pairs],4)
    s+='''def triangle (k : Nat) := k*(k-1)/2
def tetra (k : Nat) := k*(k-1)*(k-2)/6
def physicalCode (j : Nat) : Nat :=
  if j < 560 then
    let ab := triplePrefix j
    let a := ab/16
    let b := ab%16
    let start := (560-tetra (16-a))+(triangle (15-a)-triangle (16-b))
    16*ab+(b+1+(j-start))
  else if j < 1040 then
    let i := (j-560)%120
    let a := pairPrefix i
    let b := a+1+(i-(120-triangle (16-a)))
    4096+256*(1+(j-560)/120)+16*a+b
  else 0
'''
    w=HERE/'H3-c48-hybrid';old=(HERE/'PhysicalAtoms.lean').read_text()
    replaced=old[:old.index('def physicalCode')]+s+old[old.index('def point ('):]
    (w/'PhysicalCompact.lean').write_text(replaced)
    probe='import PhysicalAtoms\nnamespace W386PhysicalCheck\n'+s
    for a in range(0,1040,32):
        probe+=f'theorem eq{a} : ((List.range {min(32,1040-a)}).all fun k => decide (physicalCode ({a}+k) = W386Physical.physicalCode ({a}+k))) = true := by decide +kernel\n'
    probe+='end W386PhysicalCheck\n'+''.join(f'#print axioms W386PhysicalCheck.eq{a}\n' for a in range(0,1040,32))
    return replaced,probe,w
if __name__=='__main__':
 s,p,w=generate();lean=Path(sys.argv[1]).resolve()
 env=dict(os.environ,LEAN_PATH=str(HERE));start=time.monotonic()
 r=subprocess.run([str(lean),'-j1','-M','1000','-DmaxRecDepth=20000','--stdin'],input=p,env=env,cwd=w,text=True,capture_output=True)
 print(len(s.encode()),r.returncode,(r.stdout+r.stderr)[-220:],flush=True)
 assert r.returncode==0 and len(r.stdout.splitlines())==33 and all('sorryAx' not in l and l.endswith('[propext]') for l in r.stdout.splitlines())
 (w/'physical-lookup-audit.json').write_text(json.dumps(dict(compiler=subprocess.check_output([str(lean),'--version'],text=True).strip(),count=1040,bytes=len(s.encode()),sha256=sha256(s.encode()).hexdigest(),seconds=round(time.monotonic()-start,2),stdout=r.stdout),indent=2)+'\n')
