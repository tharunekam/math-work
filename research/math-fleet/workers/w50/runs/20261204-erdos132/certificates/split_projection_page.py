"""Split a normalized geometry page into small cell checks, preserving its public Lean declarations."""
import argparse
from pathlib import Path
import re

def split(path,out,size):
    src=path.read_text().splitlines()
    header=next(i+1 for i,t in enumerate(src) if t=='set_option maxHeartbeats 0')
    content=[];cells=[];i=header
    while i<len(src):
        if re.match(r'@\[expose\] def c[0-9]+_[0-9]+ : Cell',src[i]):
            if not src[i+1].startswith('theorem ok'):raise ValueError('missing cell proof')
            cells.append(src[i:i+2]);i+=2
        else:content.append(src[i]);i+=1
    if not cells:raise ValueError('page has no cells')
    ns=next(t.removeprefix('namespace ') for t in src if t.startswith('namespace '))
    out.mkdir(parents=True,exist_ok=True);imports=[]
    for j in range(0,len(cells),size):
        block=cells[j:j+size];m=path.stem+'Cells'+str(j//size);imports.append(m)
        decl=block[-1][-1].split()[1]
        lines=src[:header]+[l for pair in block for l in pair]+[f'end {ns}',f'#print axioms {ns}.{decl}']
        (out/(m+'.lean')).write_text('\n'.join(lines)+'\n')
    (out/path.name).write_text('\n'.join(['module']+['public import '+m for m in imports]+src[1:header]+content)+'\n')
    order=imports+[path.stem]
    (out/(path.stem+'.order')).write_text('\n'.join(order)+'\n')
    return order

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('page',type=Path);p.add_argument('output',type=Path);p.add_argument('--size',type=int,default=18)
    a=p.parse_args();print('bounded modules',len(split(a.page,a.output,a.size)))
