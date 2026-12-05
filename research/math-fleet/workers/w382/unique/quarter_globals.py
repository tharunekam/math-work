"""Generate the universal quarter bounds using original progression-packing certificates."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent/'search'))
from verify_fiber import derive,replay
from parity import bits,linear_progressions

out=here/'quarters';out.mkdir(exist_ok=True);width=22;cap=13
rows={bits(r):(r[0],r[1]-r[0]) for r in linear_progressions(width)}
raw=derive(sorted(rows),cap,width);assert replay(raw,sorted(rows),cap,width)==len(raw)
stream=iter(raw);nodes=[];stats=Counter()
def walk(yes,no,dropped):
    term=next(stream);n=len(nodes);nodes.append(None)
    if term[0]=='split':
        _,i,new=term
        l=walk([i]+yes,no,dropped|new);r=walk(yes,[i]+no,dropped|new)
        nodes[n]=('split',yes,no,i,l,r);return n
    reps={r & ~bits(yes):ad for r,ad in rows.items()}
    if term[0]=='conflict':
        a,d=reps[0];assert all(a+k*d in yes for k in range(4));cert=f'(.conflict {a} {d})'
    else:
        _,new,disjoint=term;table=[reps[1<<i] for i in range(width) if (new|dropped)>>i&1]+[reps[r] for r in disjoint]
        omitted=list(no)
        for a,d in table:
            rest=[a+k*d for k in range(4) if a+k*d not in yes];assert rest and 0<=a and 0<d and a+3*d<width;omitted.extend(rest)
        assert len(omitted)==len(set(omitted)) and width<=cap+len(no)+len(table)
        cert='(.packing ['+', '.join(f'({a}, {d})' for a,d in table)+'])';stats['packing_rows']+=len(table)
    stats[term[0]]+=1;nodes[n]=('leaf',yes,no,cert);return n
root=walk([],[],0);assert next(stream,None) is None and root==0 and len(nodes)==len(raw)
ns='Erdos142Interval90.UniversalQuarters'
def src(imports,lines):
    return '\n'.join('import '+s for s in imports)+'\n\nnamespace '+ns+'\n\nopen FourTermInterval FourTermInterval.Packing\n\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0\n\n'+'\n\n'.join(lines)+'\n\nend '+ns+'\n'
base=src(['PackingCheck'],['''def Bound (yes no : List Nat) : Prop :=
  ∀ (s : Nat → Bool), Free s 22 → (∀ i ∈ yes, s i = true) →
    (∀ i ∈ no, i < 22 ∧ s i = false) → count s 0 22 ≤ 13''','''theorem packed {yes no : List Nat} (t : Certificate)
    (ok : check 22 13 t yes no = true) : Bound yes no :=
  fun _ h hy hn => sound h t yes no hy hn ok''','''theorem splitBound {yes no : List Nat} (i : Nat) (small : i < 22)
    (on : Bound (i::yes) no) (off : Bound yes (i::no)) : Bound yes no := by
  intro s free hy hn
  cases selected : s i with
  | true => exact on s free (by simpa [selected] using hy) hn
  | false => exact off s free hy (by simpa [selected, small] using hn)'''])
(out/'QuarterUniversalBase.lean').write_text(base)
def leaf_count(n):return 1 if nodes[n][0]=='leaf' else leaf_count(nodes[n][4])+leaf_count(nodes[n][5])
modules=[];joins=[]
def line(n):
    term=nodes[n];kind,y,z=term[:3]
    proof='packed '+term[3]+' (by decide +kernel)' if kind=='leaf' else f'splitBound {term[3]} (by decide) case{term[4]} case{term[5]}'
    return f'theorem case{n} : Bound {y} {z} :=\n  {proof}'
def emit_block(n):
    if leaf_count(n)<=12:
        name=f'Quarter22Part{len(modules):02}';modules.append(name);lines=[]
        def emit(k):
            if nodes[k][0]=='split':emit(nodes[k][4]);emit(nodes[k][5]);
            l=line(k);lines.append(l if k==n else 'private '+l)
        emit(n);(out/(name+'.lean')).write_text(src(['QuarterUniversalBase'],lines));return
    emit_block(nodes[n][4]);emit_block(nodes[n][5]);joins.append('private '+line(n))
emit_block(0)
final=src(modules,joins+['''theorem upper22 {s : Nat → Bool} (free : Free s 22) : count s 0 22 ≤ 13 :=
  case0 s free (by simp) (by simp)''','''theorem upper23 {s : Nat → Bool} (free : Free s 23) : count s 0 23 ≤ 14 := by
  let t (i : Nat) := s (i+1)
  have shifted : Free t 22 := by
    intro a d hd hi h0 h1 h2 h3
    apply free (a+1) d hd (by omega) h0
    · simpa only [t, show a+1+d = a+d+1 by omega] using h1
    · simpa only [t, show a+1+2*d = a+2*d+1 by omega] using h2
    · simpa only [t, show a+1+3*d = a+3*d+1 by omega] using h3
  have bound := upper22 shifted
  change count s 1 22 ≤ 13 at bound
  change (if s 0 then 1 else 0) + count s 1 22 ≤ 14
  split <;> omega''','#print axioms upper22','#print axioms upper23']);(out/'Quarter22And23.lean').write_text(final)
manifest={'nodes':len(nodes),'blocks':len(modules),**stats,'modules':['QuarterUniversalBase']+modules+['Quarter22And23'],'bounds':{'22':13,'23':14},'sources':{p.stem:sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob('*.lean'))}};(out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print({k:v for k,v in manifest.items() if k not in ['modules','sources']})
