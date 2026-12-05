"""Emit Lean inequalities directly in the four real weights from exact rational cones."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,permutations,product
from pathlib import Path
from math import gcd,lcm
import argparse,gzip,json

words=[t for t in combinations_with_replacement(range(4),3) if t[0]!=t[2]]
base_rays=[tuple(int(i<=j) for i in range(4)) for j in range(4)]
names=['a','b','c','d']
def model(arcs,mask):
    active={t for i,t in enumerate(combinations(range(4),3)) if mask>>i&1}
    for (i,j),arrow in zip(combinations(range(4),2),arcs):
        if arrow:active.add((i,i,j) if arrow==1 else (i,j,j))
    return sum(1<<words.index(t) for t in active)

def mon(t,variables):
    pieces=[]
    for i in sorted(set(t)):
        n=t.count(i);pieces.append(variables[i]+('^'+str(n) if n>1 else ''))
    return '*'.join(pieces)

def score(m):
    terms=[str(len(set(permutations(t))))+'*'+mon(t,names) for i,t in enumerate(words) if m>>i&1]
    return ' + '.join(terms) or '0'

def inv(rays):
    a=[[Fraction(rays[j][i]) for j in range(4)]+[Fraction(i==j) for j in range(4)] for i in range(4)]
    for c in range(4):
        k=next(i for i in range(c,4) if a[i][c]);a[c],a[k]=a[k],a[c]
        p=a[c][c];a[c]=[v/p for v in a[c]]
        for i in range(4):
            if i==c:continue
            p=a[i][c];a[i]=[v-p*w for v,w in zip(a[i],a[c])]
    den=lcm(*(v.denominator for r in a for v in r[4:]))
    return [[int(v*den) for v in r[4:]] for r in a],den

def linear(row):
    return '('+(' + '.join((v if n==1 else f'({n}:ℝ)*{v}') for n,v in zip(row,names) if n) or '0')+')'

def shared():
    terms=['coefficient m '+str(i)+' * ('+str(len(set(permutations(t))))+'*'+mon(t,names)+')' for i,t in enumerate(words)]
    return ('import Mathlib.Tactic\n\nnamespace FleetHelpers.FourColorScore\n\n'
            'def coefficient (m i : Nat) : ℝ := if m.testBit i then 1 else 0\n\n'
            'def score (m : Nat) (a b c d : ℝ) : ℝ :=\n  '+' +\n  '.join(terms)+'\n\n'
            'def SortedBound (m : Nat) : Prop :=\n  ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → 0 ≤ d →\n'
            '    9*score m a b c d ≤ 5*(a+b+c+d)^3\n\nend FleetHelpers.FourColorScore\n')

def emit(arcs,mask,tree,idx):
    m=model(arcs,mask)
    raw=score(m)
    lines=['import FleetHelpers.FourColorScore','',f'namespace FleetHelpers.FourColorCase{idx:04d}','','open FleetHelpers.FourColorScore','',
        f'theorem bound : SortedBound {m} := by','  intro a b c d hab hbc hcd hd','  have eval : score '+str(m)+' a b c d = '+raw+' := by']
    for i in range(16):lines.append(f'    have e{i} : coefficient {m} {i} = {int(bool(m>>i&1))} := by rfl')
    lines.append('    simp only [score,'+','.join(f'e{i}' for i in range(16))+']')
    lines.append('    all_goals ring')
    lines.append('  rw [eval]')
    triples=list(product(range(4),repeat=3))
    def cxyz(i,j,k):
        t=tuple(sorted((i,j,k)));return -4 if t in words and m>>words.index(t)&1 else 5
    cells=[(i,j,k,cxyz(i,j,k)) for i,j,k in triples]
    def visit(rays,node,prefix,depth=0):
        coeff,den=inv(rays)
        if node:
            i,j,mode,left,right=node
            alpha=sum(rays[j]) if mode else 1;beta=sum(rays[i]) if mode else 1
            expr=[alpha*x-beta*y for x,y in zip(coeff[j],coeff[i])]
            lines.append(prefix+f'by_cases h{depth} : 0 ≤ '+linear(expr))
            r=tuple(alpha*x+beta*y for x,y in zip(rays[i],rays[j]));g=gcd(*r);r=tuple(x//g for x in r)
            for pos,branch in [(i,left),(j,right)]:
                sub=rays.copy();sub[pos]=r
                lines.append(prefix+'·');visit(sub,branch,prefix+'  ',depth+1)
            return
        for j,row in enumerate(coeff):
            lines.append(prefix+f'let y{j} : ℝ := '+linear(row))
            lines.append(prefix+f'have hy{j} : 0 ≤ y{j} := by dsimp [y{j}]; linarith')
        terms=[];ys=['y0','y1','y2','y3']
        for t in combinations_with_replacement(range(4),3):
            a,b,c=[rays[x] for x in t]
            val=len(set(permutations(t)))*sum(tensor*a[i]*b[j]*c[k] for i,j,k,tensor in cells)
            assert val>=0
            if val:terms.append(str(val)+'*'+mon(t,ys))
        pos=' + '.join(terms) or '0'
        lines.append(prefix+'have positive : (0:ℝ) ≤ '+pos+' := by positivity')
        lines.append(prefix+'have expansion : '+pos+' = '+str(den**3)+'*(5*(a+b+c+d)^3 - 9*('+raw+')) := by')
        lines.append(prefix+'  dsimp [y0,y1,y2,y3]');lines.append(prefix+'  ring')
        lines.append(prefix+'rw [expansion] at positive')
        lines.append(prefix+'linarith only [positive]')
    visit(base_rays.copy(),tree,'  ')
    lines.extend(['',f'end FleetHelpers.FourColorCase{idx:04d}',''])
    return '\n'.join(lines)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('packet',type=Path);p.add_argument('output',type=Path);p.add_argument('--rows',type=int,nargs='*')
    a=p.parse_args();packet=json.loads(gzip.decompress(a.packet.read_bytes()));a.output.mkdir(parents=True,exist_ok=True)
    (a.output/'FourColorScore.lean').write_text(shared())
    for i in list(range(len(packet['rows']))) if a.rows is None else a.rows:
        (a.output/f'FourColorCase{i:04d}.lean').write_text(emit(*packet['rows'][i],i))
