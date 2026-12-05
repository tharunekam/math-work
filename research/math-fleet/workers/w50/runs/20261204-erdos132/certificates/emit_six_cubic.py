"""Encode the independently supplied six-site homogeneous cubic identities for Lean."""
import argparse
import gzip
import hashlib
from itertools import combinations
import json
from pathlib import Path


def render(cert):
    pattern=cert['pattern']
    if cert['n']!=6 or len(pattern)!=15 or max(pattern)>=4 or not cert['scale']:
        raise ValueError('malformed six-site pattern')
    edges=list(combinations(range(6),2))
    factors=[]
    for vals,exponent in cert['product']:
        if len(vals)==1:
            i,j=edges[pattern.index(vals[0])]
            factor=f'.variable {vals[0]} {i} {j}'
        elif len(vals)==2 and vals[0]!=vals[1]:
            factor=f'.difference {vals[0]} {vals[1]}'
        else:
            raise ValueError('invalid nonzero factor')
        factors.extend([factor]*exponent)
    if len(factors)!=3:
        raise ValueError('certificate is not homogeneous cubic')
    terms=[]
    for b,r,c,m in cert['terms']:
        if len(m)!=1 or any(m[0][1]) or max([b]+r+c)>5 or min([b]+r+c)<0:
            raise ValueError('invalid constant coefficient or minor')
        triple=lambda v:'⟨'+', '.join(map(str,v))+'⟩'
        terms.append(f'({m[0][0]}, ⟨{b}, {triple(r)}, {triple(c)}⟩)')
    return f"⟨{cert['scale']}, ⟨"+', '.join(factors)+'⟩, [\n  '+',\n  '.join(terms)+']⟩'


def emit(source, models, output, selected, page_size):
    output.mkdir(parents=True,exist_ok=True)
    catalogue={tuple(map(int,code)):(int(i),kind) for i,kind,n,code in map(str.split,models.read_text().splitlines()) if n=='6'}
    entries={}
    with gzip.open(source,'rt') as file:
        for line in file:
            data=json.loads(line)
            i,kind=catalogue[tuple(data['pattern'])]
            if kind!='F' or i in entries:
                raise ValueError('certificate is not a distinct rejected six-site catalogue row')
            entries[i]=data
    if set(entries)!={i for i,status in catalogue.values() if status=='F'}:
        raise ValueError('not all rejected six-site catalogue rows have been supplied')
    ids=sorted(entries if selected is None else selected)
    result={'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'catalogue_sha256':hashlib.sha256(models.read_bytes()).hexdigest(),
            'all_rejected_roots':len(entries),'roots':ids,'pages':{},'source_sha256':{}}
    for start in range(0,len(ids),page_size):
        group=ids[start:start+page_size];name=f'SixCubicFrom{group[0]}To{group[-1]}'
        ns='Erdos132.Coverage.SixCubic.'+name
        lines=['module','public import SixCubicCheck','public import CoverageCatalogue','public section',f'namespace {ns}',
               'open Erdos132.Coverage.Catalogue','set_option maxRecDepth 65536','set_option maxHeartbeats 0']
        for i in group:
            lines += [f'@[expose] def c{i} : Cert := '+render(entries[i]),
                      f'theorem verified{i} : check (codes ({i} : Id)) c{i} = true := by decide']
        lines += [f'end {ns}']+[f'#print axioms {ns}.verified{i}' for i in group]
        path=output/(name+'.lean');path.write_text('\n'.join(lines)+'\n')
        result['pages'][name]=group
        result['source_sha256'][path.name]=hashlib.sha256(path.read_bytes()).hexdigest()
    print(len(entries),'exact F roots;',len(ids),'encoded in',len(result['pages']),'bounded modules')
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path);p.add_argument('models',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--roots',nargs='+',type=int)
    p.add_argument('--page-size',type=int,default=4)
    args=p.parse_args()
    info=emit(args.certificate,args.models,args.output,args.roots,args.page_size)
    (args.output/'six-cubic-manifest.json').write_text(json.dumps(info,indent=2)+'\n')
