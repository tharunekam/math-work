"""Distribute the 4,096-row induction base across independent kernel jobs."""
from pathlib import Path
import argparse,re
cli=argparse.ArgumentParser();cli.add_argument('source',type=Path);cli.add_argument('out',type=Path);cli.add_argument('--section',type=int,default=256);a=cli.parse_args()
s=a.source.read_text();start=re.search(r'^theorem range_\d+_\d+ :',s,re.M).start();common=s[:start];rest=s[start:];mid=rest.index('\ntheorem covered :');proof=rest[:mid];conclusion=rest[mid:]
pat=r'^theorem range_(\d+)_(\d+) : [^\n]+\n  [^\n]+'
parsed=list(re.finditer(pat,proof,re.M));assert parsed
ns='Erdos132.Coverage.Base';out=a.out;out.mkdir(exist_ok=True,parents=True)
common_name='C4BaseData';(out/(common_name+'.lean')).write_text(common+f'\nend {ns}\n')
def header(names):return '\n'.join(['module',*('public import '+n for n in names),'public section',f'namespace {ns}','open Erdos132.Coverage',''])+'\n'
groups={};top=[]
for match in parsed:
 size,first=map(int,match.group(1,2))
 if size<=a.section:
  assert first//a.section==(first+size-1)//a.section
  groups.setdefault(first//a.section,[]).append(match[0])
 else:top.append(match[0])
names=[]
for group,decl in sorted(groups.items()):
 name=f'C4BasePart{group}';names.append(name);(out/(name+'.lean')).write_text(header([common_name])+'\n'.join(decl)+f'\nend {ns}\n')
root='C4BaseResult';(out/(root+'.lean')).write_text(header([common_name,*names])+'\n'.join(top)+conclusion);(out/'order.txt').write_text('\n'.join([common_name,*names,root])+'\n');print(len(names),'parts')
