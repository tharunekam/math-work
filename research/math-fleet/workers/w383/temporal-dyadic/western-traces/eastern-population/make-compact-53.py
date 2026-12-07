"""Generate a shallow declaration graph and complete kernel proof for the 53/9 Rule 30 bound."""
import json
from pathlib import Path
import sys

table=json.loads(Path(sys.argv[1]).read_text())
dst=Path(sys.argv[2])
dst.mkdir(exist_ok=True,parents=True)
leaf,root,nodes=table['leaf'],table['root'],table['nodes']
assert (leaf,root,len(nodes))==(73,10815,10743)
refs=[0]*(root+1)
for index,(a,b) in enumerate(nodes,leaf):
    assert 0<=a<index and 0<=b<index
    refs[a]+=1
    refs[b]+=1
size=[1]*leaf
cuts={root}
for index,(a,b) in enumerate(nodes,leaf):
    n=1+size[a]+size[b]
    if n>=128 or (refs[index]>=3 and n>=12):
        cuts.add(index)
        n=1
    size.append(n)

def expr(i,inside=False):
    if i<leaf:
        return f"(l {i})"
    if i in cuts and not inside:
        return f"r{i}"
    a,b=nodes[i-leaf]
    return f"(b {expr(a)} {expr(b)})"

def write(name,lines):
    (dst/(name+'.lean')).write_text('\n'.join(lines)+'\n')

ns='Rule30EasternCompact'
defs=['prelude','import DecisionPotentials',f'namespace {ns}',
      'open Rule30DecisionPotential (Rank)','private abbrev l := Rank.leaf','private abbrev b := Rank.branch']
for i in sorted(cuts):
    visibility='' if i==root else 'private '
    defs.append(f'{visibility}def r{i} : Rank := {expr(i, True)}')
defs.append(f'end {ns}')
write('EasternCompactRank',defs)
for i in range(8):
    bits=['true' if (i>>j)&1 else 'false' for j in (2,1,0)]
    b,c,d=bits
    write(f'EasternCompactCase{i}',['prelude','import EasternCompactRank',f'namespace {ns}',
        'open Rule30DecisionPotential (check)','open Rule30SharpFlipTransfer (tick bit)',
        'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
        f'theorem case{i} : check 35 ((r{root}.take {c}).take {d}) (r{root}.take (tick {b} {c} {d}))',
        f'    {c} {d} (9*bit {d}) (53*bit {b}) = true := by decide +kernel',
        f'end {ns}',f'#print axioms {ns}.case{i}'])
lines=['prelude']+[f'import EasternCompactCase{i}' for i in range(8)]+[
    f'namespace {ns}','open Rule30DecisionPotential (population)','open Rule30SharpFlipTransfer (Orbit Law bit)',
    'open Rule30WindowSum (total)','set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
    f'private theorem cap : r{root}.maxValue≤72 := by decide +kernel',
    'theorem black_population (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :',
    '    9*total (fun i => bit (x (a+i) (z+2))) n ≤ 53*total (fun i => bit (x (a+i) z)) n+72 := by',
    f'  apply population r{root} 9 53 35 72 cap _ x law a n z','  intro b c d','  cases b <;> cases c <;> cases d']
lines += [f'  · exact case{i}' for i in range(8)]+[f'end {ns}',f'#print axioms {ns}.black_population']
write('EasternCompactPopulation',lines)
