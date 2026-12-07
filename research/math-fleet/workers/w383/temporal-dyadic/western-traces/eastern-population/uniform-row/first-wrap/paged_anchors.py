"""Build small Lean proof pages that compare actual scalar Rule 30 words at successive anchors."""
import argparse
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument('width',type=int); parser.add_argument('gate_depth',type=int)
parser.add_argument('blocks',type=int);parser.add_argument('output',type=Path)
parser.add_argument('--page',type=int,default=16)
parser.add_argument('--chunk',type=int,default=4096)
parser.add_argument('--chunk-after',type=int,default=0)
a=parser.parse_args()
w,k,B=a.width,a.gate_depth,a.blocks
D=4096; P=D*B; Q=2*P; ns=f'WrapAnchor{P}';root=a.output
assert w>=2*k and 0<k<=D and B>0
def tick(s):return (s^((s<<1)|(s<<2)))% (1<<w)
rows=[1];s=1
for i in range(P):
    s=tick(s)
    if (i+1)%D==0: rows.append(s)
assert rows[-1]==1
def write(name,lines):
    (root/(name+'.lean')).write_text('\n'.join(lines)+'\n')
    return name
data=write(ns+'Data',['prelude','import ScalarSteps','',f'namespace {ns}','open Rule30CyclicAnchors','',
    'private def data : Array Nat := #[',',\n'.join('  '+', '.join(hex(s) for s in rows[i:i+8]) for i in range(0,len(rows),8)),']','',
    'def stored (b : Nat) : Nat := data[b]?.getD 0','',
    'def Entry (b : Nat) : Prop :=',
    f'  walk {w} {D} (stored b) = stored (b+1) ∧',
    f'    (b=0 ∨ rejected {w} {k} 0 (stored b) = true ∧ rejected {w} {k} 4 (stored b) = true)','',
    'def Rows (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → Entry i','',
    'theorem single (i : Nat) (h : Entry i) : Rows i (i+1) := by',
    '  intro b hlo hhi','  have hb : b = i := by omega','  simpa only [hb] using h','',
    'theorem join {a b c : Nat} (left : Rows a b) (right : Rows b c) : Rows a c := by',
    '  intro i lo hi','  by_cases h : i < b','  · exact left i lo h','  · exact right i (by omega) hi','',
    f'end {ns}'])
def tree(names):
    if len(names)==1:return names[0]
    m=len(names)//2
    return '(join '+tree(names[:m])+' '+tree(names[m:])+')'
modules=[data];pages=[]
for lo in range(0,B,a.page):
    hi=min(B,lo+a.page); page=f'page_{lo}_{hi}';pages.append(page)
    lines=['prelude',f'import {data}','',f'namespace {ns}','open Rule30CyclicAnchors','']
    if lo>=a.chunk_after and a.chunk<D:
        lines += [f'private theorem seqWalk {{n m a b c : Nat}} (one : walk {w} n a=b) (two : walk {w} m b=c) :',f'    walk {w} (n+m) a=c := by rw [walk_add,one,two]','']
    leaves=[]
    for i in range(lo,hi):
        v=hex(rows[i]); after=hex(rows[i+1]);leaves.append(f'row{i}')
        chunk = a.chunk if i>=a.chunk_after else D
        assert D%chunk==0
        if chunk==D:
            lines+=['set_option maxRecDepth 100000 in','set_option maxHeartbeats 3000000 in',
                    f'private theorem step{i} : walk {w} {D} {v} = {after} := by decide +kernel','']
        else:
            ts=rows[i];subproofs=[]
            for j in range(D//chunk):
                vs=ts
                for _ in range(chunk): ts=tick(ts)
                nm=f'part{i}_{j}';subproofs.append(nm)
                lines += ['set_option maxRecDepth 10000 in',f'private theorem {nm} : walk {w} {chunk} {hex(vs)} = {hex(ts)} := by decide +kernel']
            def link(parts):
                if len(parts)==1: return parts[0]
                split=len(parts)//2
                return '(seqWalk '+link(parts[:split])+' '+link(parts[split:])+')'
            lines += [f'private theorem step{i} : walk {w} {D} {v} = {after} :=', '  '+link(subproofs),'']
        if i:
            lines+=[f'private theorem fail{i} : rejected {w} {k} 0 {v} = true ∧',
                    f'    rejected {w} {k} 4 {v} = true := by decide +kernel','']
        leaf='Or.inr fail'+str(i) if i else 'Or.inl rfl'
        if B>128: lines+=['set_option maxRecDepth 12000 in']
        lines+=[f'private theorem row{i} : Rows {i} {i+1} := single {i} ⟨step{i}, {leaf}⟩','']
    lines += [f'theorem {page} : Rows {lo} {hi} :=', '  '+tree(leaves),'',f'end {ns}',f'#print axioms {ns}.{page}']
    modules.append(write(ns+f'Page{lo}',lines))
lines=['prelude','import CyclicAnchors']+['import '+name for name in modules[1:]]+['',f'namespace {ns}','open Rule30PairSeparation (RuleLaw)','open Rule30CyclicAnchors','',
    f'private theorem all_rows : Rows 0 {B} :=', '  '+tree(pages),'',
    f'theorem anchors : Anchored {w} {D} {B} stored :=','  ⟨by decide +kernel, by decide +kernel, fun b => (all_rows b.val (Nat.zero_le _) b.isLt).1⟩','',
    '/-- A sufficient finite exclusion at every positive circumference of the actual singleton orbit. -/',
    'theorem only_two_classes (x : Nat → Int → Bool) (ux : RuleLaw x)',
    '    (seed : ∀ z : Int, x 0 z = decide (z = 0)) (n : Nat) (pos : 0 < n)',
    '    (agree : x n 0 = Rule30RingCount.ringRow (Rule30FirstWrap.singleWord n) n 0) :',
    f'    n % {Q} = 0 ∨ n % {Q} = 8 := by',
    '  have base := Wrap4096.only_two_classes x ux seed n pos agree',
    '  let m := n/2','  have eq : n=2*m := by dsimp [m]; omega',f'  let b := (m % {P}) / {D}',f'  let q := m / {P}',f'  let a := m % {D}',
    f'  have hb : b < {B} := by dsimp [b]; omega',
    f'  have decomp : m = q*({B}*{D}) + b*{D} + a := by dsimp [q,b,a]; omega',
    '  have hA : a=0 ∨ a=4 := by dsimp [a]; omega','  by_cases zero : b=0','  · dsimp [b] at zero; omega',
    '  · have exc := (all_rows b (Nat.zero_le _) hb).2.resolve_left zero',
    f'    have bad : rejected {w} {k} a (stored b) = true := by',
    '      rcases hA with h|h','      · rw [h]; exact exc.1','      · rw [h]; exact exc.2',
    '    rw [eq] at agree',f'    exact False.elim ((rejection x ux seed {w} {D} {B} {k} stored anchors q b a m',
    '      (by omega) (by decide) (by omega) (by omega) decomp bad) agree)','',
    f'end {ns}', f'#print axioms {ns}.anchors',f'#print axioms {ns}.only_two_classes']
if B>128:
    idx=next(i for i,s in enumerate(lines) if s.startswith('theorem anchors'))
    lines.insert(idx,'set_option maxRecDepth 12000 in')
modules.append(write(ns,lines))
print('\n'.join(modules))
