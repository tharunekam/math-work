"""Check triples via their three compatible pairs; emit explicit obstruction/retained embeddings."""
import argparse
from collections import Counter
from itertools import groupby,product
import json,lzma
from pathlib import Path
from reduced_geometry import SmallPatterns

p=argparse.ArgumentParser(description=__doc__);p.add_argument('table',type=Path);p.add_argument('terminals',type=Path);p.add_argument('--witnesses',type=Path);p.add_argument('--summary',type=Path);a=p.parse_args();base=Path(__file__).resolve().parent
oracle=SmallPatterns(base) if a.witnesses else None
positive={}
for line in a.terminals.read_text().splitlines():
    old,x,second,third,w=map(int,line.split());positive[old,x,second%4096,third%4096,second>>12,(third>>12)&3,third>>14]=w
seen=set();counts=Counter();by_parent=[];colours=[tuple(c for c in range(4) if mask>>c&1)for mask in range(16)]
out=lzma.open(a.witnesses,'wt',preset=2) if a.witnesses else None
with a.table.open() as lines:
 for parent,items in groupby(lines,key=lambda line:int(line.split()[1])):
    rows=set();edge={}
    for line in items:
        tag,_,*vals=line.split();nums=tuple(map(int,vals))
        if tag=='S':
            (x,)=nums
            if x in rows:raise ValueError('duplicate single row')
            rows.add(x)
        elif tag=='P':
            x,y,c=nums;d=edge.setdefault(x,{});mask=d.get(y,0)
            if mask>>c&1:raise ValueError('duplicate pair')
            d[y]=mask|(1<<c)
        else:raise ValueError('unknown record')
    for x,nbs in edge.items():
        if x not in rows:raise ValueError('unlisted row')
        for y,mask in nbs.items():
            if y not in rows or edge.get(y,{}).get(x)!=mask:raise ValueError('invalid oriented compatibility table')
    c=Counter();c['roots']=1;c['singles']=len(rows);c['single_assignments']=4096;c['pair_assignments']=4*len(rows)**2;c['compatible_pairs']=sum(m.bit_count() for nbs in edge.values() for m in nbs.values())
    for x,nbs in edge.items():
      for y,mxy in nbs.items():
        ynbs=edge[y]
        for z in nbs.keys()&ynbs.keys():
            mxz=nbs[z];myz=ynbs[z];c['ordered_triangles']+=1
            for cxy,cxz,cyz in product(colours[mxy],colours[mxz],colours[myz]):
                c['terminal_candidates']+=1;k=(parent,x,y,z,cxy,cxz,cyz)
                w=positive.get(k)
                if w is not None:c['retained']+=1;seen.add(k)
                elif oracle:
                    w=oracle.refute(oracle.ambient(parent,(x,y,z),(cxy,cxz,cyz)),3)
                    if w is None:raise ValueError(('uncovered triangle',k))
                    c['forbidden']+=1
                if out:out.write(' '.join(map(str,(*k,w)))+'\n')
    counts.update(c);by_parent.append([parent,dict(c)])
if out:out.close()
# Parents with no individually compatible row have no TSV line. They have an
# empty pair graph and no triangles, but their 4096 single assignments count.
from check_witnesses import read_models
all_models=read_models(base/'models.tsv')
excluded=set(json.loads((base/'relaxed-nine-selected.json').read_text())['chosen_ids'])
expected={i for i,m in enumerate(all_models) if m[0]==6 and i not in excluded}
visited={i for i,_ in by_parent}
if not visited<=expected:raise ValueError('unexpected six-site parent')
for parent in sorted(expected-visited):
    c={'roots':1,'single_assignments':4096,'singles':0};counts.update(c);by_parent.append([parent,c])
by_parent.sort()
if seen!=set(positive):raise ValueError('missing terminal positive')
print(dict(counts),flush=True)
if a.summary:a.summary.write_text(json.dumps({'total':dict(counts),'parents':by_parent},separators=(',',':'))+'\n')
