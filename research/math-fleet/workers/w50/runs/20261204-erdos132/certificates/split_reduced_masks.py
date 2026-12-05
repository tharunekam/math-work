"""Split placed-mask proofs into bounded Lean units, preserving every public declaration."""
from pathlib import Path
import re


def split_masks(folder, stem, size=6):
    source=folder/(stem+'.lean')
    lines=source.read_text().splitlines()
    starts=[i for i,l in enumerate(lines) if re.match(r'@\[expose\] def ref\d+ :',l)]
    if not starts:raise ValueError('no placed masks in '+stem)
    if len(starts)<=size:return [stem]
    end=next(i for i,l in enumerate(lines) if l.startswith('end '))
    ns=lines[end][4:]
    parts=[]
    for first in range(0,len(starts),size):
        last=min(first+size,len(starts))
        text=lines[starts[first]:starts[last] if last<len(starts) else end]
        m=re.search(r'^theorem mask(\d+) :',next(l for l in reversed(text) if l.startswith('theorem mask')))
        decl='mask'+m[1]
        part=stem+'Part'+str(first//size)
        body=lines[:starts[0]]+text+[lines[end],f'#print axioms {ns}.{decl}']
        (folder/(part+'.lean')).write_text('\n'.join(body)+'\n')
        parts.append(part)
    source.write_text('\n'.join(['module']+['public import '+part for part in parts]+lines[end+1:])+'\n')
    return parts+[stem]
