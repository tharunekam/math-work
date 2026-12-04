"""Build a compact semantic certificate for each of the closed reflected leaf pairs."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from hashlib import sha256
from time import monotonic
import json,os,shutil,subprocess

HERE=Path(__file__).resolve().parent
def pack(seq,width):
    result=1
    for n in reversed(seq):
        assert 0<=n<1<<width
        result=(result<<width)|n
    return result

DECODE='''
def fields (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => w % 2^width :: fields width n (w >>> width)

def unpack (width w : Nat) := fields width (w.log2 / width) w

def label (wire : Nat) : W40Reflection.Label :=
  let point (x : Nat) : W40Coloring.Point := ⟨x%16,Nat.mod_lt _ (by decide)⟩
  ((point (wire >>> 9), point (wire >>> 5), point (wire >>> 1)), wire.testBit 0)

def cube (node : Nat) : W40Reflection.Cube :=
  (unpack 13 ((leafWords[node]?).getD 1)).map label

def left (entry : Nat) := entry % 512
def right (entry : Nat) := (entry >>> 9) % 512
def reasons (entry : Nat) := unpack 16 (entry >>> 18)

def verified (entry : Nat) := W40PairCheck.checked (cube (left entry)) (cube (right entry)) (reasons entry)
'''

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('tree',type=Path);p.add_argument('assumptions',type=Path);p.add_argument('chains',type=Path)
    p.add_argument('lean',type=Path);p.add_argument('work',type=Path);p.add_argument('--pilot',action='store_true')
    p.add_argument('--chunk',type=int,default=12)
    a=p.parse_args(); work=a.work.resolve();work.mkdir(exist_ok=True,parents=True)
    m=json.loads(a.tree.read_bytes());triples=list(combinations(range(16),3))
    rev={i:triples.index(tuple(15-z for z in reversed(t)))+1 for i,t in enumerate(triples,1)}
    words=[1]*len(m['nodes'])
    for key,r in m['nodes'].items():
        if r['status']!='solved':continue
        ls=[]
        for l in reversed(r['units']):
            x,y,z=triples[abs(l)-1]
            ls.append(2*(256*x+16*y+z)+int(l>0))
        words[int(key[1:])]=pack(ls,13)
    rows=[]
    for u,chain in zip(a.assumptions.read_text().splitlines(),a.chains.read_text().splitlines(),strict=True):
        sn,sm,*units=u.split();n,m2,s,*steps=chain.split();assert (n,m2)==(sn,sm)
        if s!='closed':continue
        src=m['nodes'][n]['units'];rem=m['nodes'][m2]['units']
        assert set(map(int,units))==set(src)|{rev[abs(l)]*(1 if l>0 else -1) for l in rem}
        rows.append((n,m2,(pack(list(map(int,steps)),16)<<18)+(int(m2[1:])<<9)+int(n[1:])))
    if a.pilot:rows=rows[:2]
    file=HERE/('PairPilot.lean' if a.pilot else 'PairData.lean')
    ns='W40PairPilot' if a.pilot else 'W40PairData'
    lines=['import PairCheck','',f'namespace {ns}','open W40Reflection W40Coloring W40Rules',
           'def leafWords : Array Nat := #['+','.join(map(hex,words))+']',DECODE]
    blocks=[rows[j:j+a.chunk] for j in range(0,len(rows),a.chunk)]
    for i,b in enumerate(blocks):
        lines+= [f'def b{i} : List Nat := ['+','.join(hex(val) for _,_,val in b)+']',
                 'set_option maxHeartbeats 4000000 in','set_option maxRecDepth 16384 in',
                 f'theorem h{i} : b{i}.all verified = true := by decide +kernel']
    lines+=['def records : List Nat := '+' ++ '.join(f'b{i}' for i in range(len(blocks))),
            'set_option maxRecDepth 16384 in','theorem certified : records.all verified = true := by',
            ('  exact h0' if len(blocks)==1 else '  simp only [records, List.all_append, '+', '.join(f'h{i}' for i in range(len(blocks)))+', Bool.and_self]'),
            'theorem result {entry : Nat} (he : entry ∈ records) (h : Coloring) (hp : Packet h)',
            '    (hu : UnitsHold h fixedUnits) (hl : Holds h (cube (left entry)))',
            '    (hr : Holds (mirror h) (cube (right entry))) : Outcome h :=',
            '  W40PairCheck.outcome (List.all_eq_true.mp certified entry he) h hp hu hl hr',
            f'end {ns}',f'#print axioms {ns}.certified',f'#print axioms {ns}.result']
    file.write_text('\n'.join(lines)+'\n')
    shutil.copyfile(file,work/file.name)
    cmd=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',file.stem+'.olean',file.name]
    start=monotonic();r=subprocess.run(cmd,cwd=work,capture_output=True,text=True)
    rec=dict(count=len(rows),blocks=len(blocks),command=cmd,exit=r.returncode,stdout=r.stdout,stderr=r.stderr,
             seconds=round(monotonic()-start,3),version=subprocess.check_output([a.lean.resolve(),'--version'],text=True).strip(),
             base_sha256=sha256((HERE/'PairCheck.lean').read_bytes()).hexdigest(),source_bytes=file.stat().st_size,
             source_sha256=sha256(file.read_bytes()).hexdigest(),tree_sha256=sha256(a.tree.read_bytes()).hexdigest(),
             assumptions_sha256=sha256(a.assumptions.read_bytes()).hexdigest(),reasons_sha256=sha256(a.chains.read_bytes()).hexdigest())
    if not r.returncode:rec['olean_sha256']=sha256((work/(file.stem+'.olean')).read_bytes()).hexdigest()
    (HERE/(file.stem+'-receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
    print(r.returncode,rec['seconds'],rec['source_bytes'],r.stdout[:1000],r.stderr[:500],flush=True)
    raise SystemExit(r.returncode)
if __name__=='__main__':main()
