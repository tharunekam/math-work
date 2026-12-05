"""Compose the exact canonical proof and its kernel-replay advice."""
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
target = 'Erdos64.erdos_64.R4.H1.R1.H1.R1.H1'
parent = 'OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1'
rows = json.loads((root/'cert/cover.json').read_text())
parts = ['import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1\nimport Mathlib\n',
         '/-!\n# Eight-cycles in graphs of degree four and order at most twenty\n\n'
         'Assume there are no squares or eight-cycles. Starting with one named vertex, '
         'enumerate every possible way to expose the four neighbors of each pivot. '
         'Certified paths rule out closing edges, and the remaining branches exceed '
         'the vertex bound or contain a forbidden cycle.\n-/']
for name in ['NewNeighbors','PathExclusion','ExactGrowth','Capacity','Transition','Cover','CheckTree']:
    lines=(root/'lean'/f'{name}.lean').read_text().splitlines()
    parts.append('\n'.join(line for line in lines if not line.startswith('import ')).strip())
parts.append('namespace W141\n\n/-- Checked local edge and cycle witnesses for the graph extension search. -/')
chunk_size = 24
refs = []
for first in range(0,len(rows),chunk_size):
    idx=first//chunk_size
    group=[]
    for i,ws,actions in rows[first:first+chunk_size]:
        paths=','.join(str(w) for w in ws)
        tbl=','.join(f'({k},{v})' for k,v in actions)
        group.append(f'  ⟨{i},[{paths}],[{tbl}]⟩')
    parts.append(f'private def rows{idx} : Array Advice := #[\n'+',\n'.join(group)+'\n]')
    refs.append(f'  | {idx} => rows{idx}[i % {chunk_size}]?.getD default')
parts.append(f'private def advice (i : ℕ) : Advice :=\n  match i / {chunk_size} with\n'+'\n'.join(refs)+'\n  | _ => default')
depths = {}
for i, (_,_,tbl) in reversed(list(enumerate(rows))):
    depths[i]=1+max((depths[code//2] for _,code in tbl if code%2==0),default=0)
parts.append(f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem whole : checkTree advice {depths[0]} 0 1 [] = true := by\n  decide +kernel')
parts.append(f'end W141\n\ntheorem OMA.solution : {parent} :=\n  W141.completeOfTree W141.advice {depths[0]} W141.whole')
dest=root/'proofs'/f'{target}.lean'
dest.parent.mkdir(exist_ok=True)
dest.write_text('\n\n'.join(parts)+'\n')
print(f'{len(rows)} rows, {depths[0]} expansions, {dest.stat().st_size} bytes')
