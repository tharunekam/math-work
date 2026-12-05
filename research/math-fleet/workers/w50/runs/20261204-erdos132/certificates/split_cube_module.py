"""Split a chunked concrete-cube module into independently checkable branches.

  python emit_cubes.py 10 5521 Whole.lean --sparse --chunk 8
  python split_cube_module.py Whole.lean out C10P5521 --depth 2

Each output shard imports the same tree, certificate data, and catalogue. The
aggregator combines verified subtree theorems; it never recomputes those leaves.
"""
import argparse
from pathlib import Path
import re

p=argparse.ArgumentParser(description=__doc__);p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('stem');p.add_argument('--depth',type=int,default=2);a=p.parse_args()
if not a.stem.isidentifier() or not 0<a.depth<=8:raise ValueError('invalid stem or depth')
s=a.source.read_text(); common,proof=s.split('set_option maxRecDepth 16000 in',1);proof='set_option maxRecDepth 16000 in'+proof
ns=re.search(r'^namespace (\S+)$',common,re.M)[1];imports=[line for line in common.splitlines() if line.startswith('open ')];out=a.out;out.mkdir(exist_ok=True,parents=True)
common_name=a.stem+'Data';(out/(common_name+'.lean')).write_text(common+f'\nend {ns}\n');start=proof.index('\ntheorem result');conclusion=proof[start:];proof=proof[:start]
chunks=re.findall(r'set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\ntheorem checked([0-3]*) : [^\n]+',proof);pieces=re.findall(r'set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\ntheorem checked[0-3]* : [^\n]+',proof)
assert chunks and len(chunks)==len(pieces) and len(chunks)==len(set(chunks))
groups={};top=[]
for path,decl in zip(chunks,pieces):
    if len(path)<a.depth:top.append(decl)
    else:groups.setdefault(path[:a.depth],[]).append(decl)

def head(names):return '\n'.join(['module',*('public import '+n for n in names),'public section',f'namespace {ns}',*imports,''])+'\n'
names=[]
for prefix,decls in sorted(groups.items()):
    name=a.stem+'B'+prefix;names.append(name);(out/(name+'.lean')).write_text(head([common_name])+'\n'.join(decls)+f'\nend {ns}\n')
root_name=a.stem+'Result';(out/(root_name+'.lean')).write_text(head([common_name,*names])+'\n'.join(top)+conclusion+'\n')
(out/'order.txt').write_text('\n'.join([common_name,*names,root_name])+'\n');print(len(names),'independent branches,',len(chunks),'small proof declarations')
