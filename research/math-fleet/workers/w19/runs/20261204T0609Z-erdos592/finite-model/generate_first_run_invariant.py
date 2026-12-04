"""Generate untrusted bitset invariant data; Lean recomputes every local consequence."""
from first_run_compact import pair_step,PAIRS
from pathlib import Path
from collections import deque
from itertools import product
from hashlib import sha256
d=Path(__file__).resolve().parent
step=lambda s,a: s if a==8 else pair_step(s,a//4,a%4+1)
def role(q,a):
    o,g=divmod(a,4);lo,hi=PAIRS[q]
    return g if o==lo else 4+g if o==hi else 8
def trans(z,a):
    v=tuple(step(s,role(q,a)) for q,s in enumerate(z))
    return v if all(s is not None for s in v) else None
st=(0,)*3;seen={st};queue=deque([st]);edges=0
while queue:
    z=queue.popleft()
    for a in range(12):
        t=trans(z,a)
        if t is not None:
            edges+=1
            if t not in seen:seen.add(t);queue.append(t)
assert (52,)*3 not in seen
m={}
for a,b,c in seen:m[a,b]=m.get((a,b),0)|(1<<c)
masks=sorted({0,*m.values()});N=len(masks)
def ar(a):return '#['+','.join(str(x) for x in a)+']'
def emit_rows(name,rows):
    out=[]
    for i,r in enumerate(rows):out.append('private def '+name+str(i)+' : Array Nat := '+ar(r))
    out.append('def '+name+' : Nat → Array Nat')
    for i in range(len(rows)):out.append('  | '+str(i)+' => '+name+str(i))
    out.append('  | _ => #[]')
    return '\n'.join(out)
data=['import Mathlib.Data.List.Basic','namespace W19FirstRunData','def masks : Array Nat := '+ar(masks)]
data.append(emit_rows('row',([masks.index(m.get((a,b),0)) for b in range(56)] for a in [])) if False else '')
data.append(emit_rows('row',[[masks.index(m.get((a,b),0)) for b in range(56)] for a in range(56)]))
ims=[]
for mask in masks:
    r=[]
    for t in range(9):
        out=0
        for c in range(56):
            if (mask>>c)&1:
                v=step(c,t)
                if v is not None:out|=1<<v
        r.append(out)
    ims.append(r)
data.append(emit_rows('image',ims));data.append('end W19FirstRunData')
(d/'W19FirstRunData.lean').write_text('\n'.join(data)+'\n')
# Avoid evaluating a giant fully instantiated universal in one kernel traversal.
s=['import W19FirstRunInvariant','namespace W19FirstRunCheck','open W19FirstRunInvariant','set_option maxHeartbeats 0','set_option maxRecDepth 8192']
for f,n in [('icheck',N),('rcheck',56)]:
    group=4
    for j in range(0,n,group):
        k=min(group,n-j)
        s.append('private theorem '+f+str(j//group)+' : (List.range '+str(k)+').all (fun i => '+f+' ('+str(j)+'+i)) = true := by decide')
    s.append('theorem '+f+'_ok (i : Nat) (hi : i<'+str(n)+') : '+f+' i = true := by')
    s.append('  have hb : i/'+str(group)+' < '+str((n+group-1)//group)+' := by omega')
    s.append('  interval_cases h : i/'+str(group))
    for j in range(0,n,group):
        k=min(group,n-j)
        s.extend(['  · have hh := List.all_eq_true.mp '+f+str(j//group)+' (i%'+str(group)+') (List.mem_range.mpr (by omega))',
                  '    have he : '+str(j)+'+i%'+str(group)+' = i := by omega','    simpa only [he] using hh'])
s+=['end W19FirstRunCheck']
(d/'W19FirstRunCheck.lean').write_text('\n'.join(s)+'\n')
print('raw',len(seen),'edges',edges,'two-state slices',len(m),'distinct BC masks',N,'expect max coordinate bound 56')
