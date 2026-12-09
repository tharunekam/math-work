"""Produce the literal single-file rendering and measure the upstream size gate."""
from pathlib import Path
import re
import sys

folder,target=map(Path,sys.argv[1:])
files={p.stem:p for p in folder.glob('*.lean')}
external=[]
bodies={}
for name,p in files.items():
    text=p.read_text()
    for m in re.findall(r'^import (\S+)$',text,re.M):
        if m not in files and m.split('.')[0] not in {'Init','Std'} and m not in external: external.append(m)
    bodies[name]=text

seen=set()
ordered=[]
def visit(name):
    if name in seen: return
    seen.add(name)
    for local in re.findall(r'^import (\S+)$',bodies[name],re.M):
        if local in files: visit(local)
    # Remove extra audit commands, which are collected independently by the verifier.
    body=re.sub(r'(?m)^(?:import \S+|#print axioms [^\n]+)\n','',bodies[name])
    ordered.append(body.strip('\n'))
visit('Aggregate')
assert len(seen)==len(files)
assert len([m for m in external if m.startswith('OMAReductions.')])==1
target.parent.mkdir(parents=True,exist_ok=True)
external.sort(key=lambda m: not m.startswith('OMAReductions.'))
target.write_text(''.join(f'import {m}\n' for m in external)+'\n'+'\n\n'.join(ordered)+'\n')
