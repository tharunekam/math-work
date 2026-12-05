"""Emit finite geometric-word checks for one parent and one contiguous range."""
import argparse,json,lzma,struct
from pathlib import Path
from check_witnesses import read_models
from emit_level import load

p=argparse.ArgumentParser(description=__doc__);p.add_argument('words',type=Path);p.add_argument('out',type=Path);p.add_argument('--root',type=int,required=True);p.add_argument('--stage',type=int,choices=(1,2),required=True);p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int,default=8);p.add_argument('--chunk',type=int,default=4);a=p.parse_args()
folder=Path(__file__).resolve().parent;models=read_models(folder/'models.tsv')
open_source=lzma.open if a.words.suffix=='.xz' else open
with open_source(a.words,'rb') as f:
    found=False
    while head:=f.read(24):
        root,stage,num=struct.unpack('<QQQ',head);data=f.read(num*8)
        if len(data)!=num*8:raise ValueError('truncated group')
        if (root,stage)==(a.root,a.stage):
            found=True;break
    if not found:raise ValueError('missing group')
words=[v[0] for v in struct.iter_unpack('<Q',data)][a.start:a.start+a.count]
if not words or a.chunk<1:raise ValueError('empty interval')
ids=set(json.loads((folder/'relaxed-nine-selected.json').read_text())['chosen_ids'])
def render(w):
    source=w&65535;m,kind,edges,_=models[source];site=[w>>(16+4*i)&15 for i in range(m)]
    palette=[w>>(52+2*c)&3 for c in range(4)];code=[0]*a.stage;mutual=None
    if kind!='F' or not (m in (4,5,7) or source in ids):raise ValueError('unapproved obstruction')
    for (i,j),color in edges:
        small,large=sorted((site[i],site[j]));shade=palette[color]
        if small<6<=large:code[large-6]|=(shade+1)<<(3*small)
        elif small>=6:mutual=shade
    if a.stage==2 and mutual is None:raise ValueError('missing mutual shade')
    return '⟨'+', '.join(map(str,[w,*code]+([mutual] if a.stage==2 else [])))+'⟩'
typ='Single' if a.stage==1 else 'Pair';ns=f'Erdos132.Coverage.RuleBatch.R{a.root}T{a.stage}S{a.start}N{len(words)}'
lines=['module','public import ProfileRules','public import ReducedExcluded','public section','namespace '+ns,'open Erdos132.Coverage.ProfileRules Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded','set_option maxRecDepth 12288','set_option maxHeartbeats 0',f'abbrev Parent := {load()[a.root][2]}',''];pages=[]
for k,start in enumerate(range(0,len(words),a.chunk)):
    page=f'page{k}';pages.append(page);lines.extend([f'@[expose] def {page} : List {typ} := ['+', '.join(render(w) for w in words[start:start+a.chunk])+']',f'theorem ok{k} : {page}.all (check{typ} Parent excluded) = true := by decide',''])
lines+=['@[expose] def pages : List (List '+typ+') := ['+', '.join(pages)+']',f'theorem checked : pages.all (fun p => p.all (check{typ} Parent excluded)) = true := by','  simp [pages, '+', '.join('ok'+str(k) for k in range(len(pages)))+']','',f'end {ns}',f'#print axioms {ns}.checked']
a.out.write_text('\n'.join(lines)+'\n')
