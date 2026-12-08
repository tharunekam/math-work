"""Partition the exact original rows into eight small, independently replayable Lean modules."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent.parent
raw=(root/'tail41/exponent_rows.json').read_bytes()
rows=json.loads(raw)
prefix='Repeated41TailRowsPart'
ns='Repeated41TailRowsAll'
names=[]
for idx in range(8):
    name=prefix+str(idx);names.append(name)
    sub=rows[(len(rows)*idx)//8:(len(rows)*(idx+1))//8]
    groups=[sub[i:i+36] for i in range(0,len(sub),36)]
    lines=['import Repeated41TailRows','',f'namespace {name}','open Repeated41TailRows','','set_option maxRecDepth 16384','set_option maxHeartbeats 0','set_option exponentiation.threshold 35000','']
    for j, group in enumerate(groups):
        lines.append(f'def rows{j} : List (Nat × List Nat) := [')
        lines.extend('  ('+str(d)+', ['+', '.join(map(str,c))+'])'+(',' if i+1<len(group) else ']') for i,(d,c) in enumerate(group))
        lines.extend(['',f'theorem checked{j} : rows{j}.all rowB = true := by decide +kernel',''])
    lines.append('def groups : List (List (Nat × List Nat)) := ['+', '.join(f'rows{j}' for j in range(len(groups)))+']')
    lines.extend(['','theorem certified {g row} (hg : g ∈ groups) (hr : row ∈ g) : rowB row=true := by','  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg','  rcases hg with '+'|'.join('rfl' for _ in groups)])
    for j in range(len(groups)):lines.append(f'  · exact List.all_eq_true.mp checked{j} _ hr')
    lines.extend(['',f'end {name}','']);(root/(name+'.lean')).write_text('\n'.join(lines))
lines=[*(f'import {name}' for name in names),'',f'namespace {ns}','open Repeated41TailRows','','/-- The input table ordered by increasing half-exponent divisor. -/','def groups : List (List (Nat × List Nat)) :=','  '+' ++ '.join(name+'.groups' for name in names),'','theorem certified {g row} (hg : g ∈ groups) (hr : row ∈ g) : rowB row=true := by','  simp only [groups, List.mem_append] at hg','  rcases hg with '+'|'.join('h' for _ in names)]
for name in names:lines.append(f'  · exact {name}.certified h hr')
lines.extend(['','theorem row_count : (groups.map List.length).sum=1646 := by decide +kernel','',f'end {ns}','']);(root/(ns+'.lean')).write_text('\n'.join(lines))
print('rows',len(rows),'input_sha256',hashlib.sha256(raw).hexdigest())
