"""Combine parity certificates, sharing syntactically identical nodes while preserving every branch."""
from argparse import ArgumentParser
from pathlib import Path
import json
from find import catalogue

def combine(k, raw, out):
    combined=[];roots=[]
    for path in raw:
        data=json.loads(path.read_text());unique={};mapping=[];nodes=[]
        for row in data['nodes']:
            indices=tuple((p,r,mapping[i]) for p,r,i in sorted(row['exceptions']))
            key=(tuple(row['shifts']),indices)
            if key not in unique:
                unique[key]=len(nodes);nodes.append(dict(shifts=list(key[0]),exceptions=indices))
            mapping.append(unique[key])
        combined.append(nodes);roots.append(mapping[data['root']])
    shifts={x for rows in combined for row in rows for x in row['shifts']}
    orig=catalogue(max(shifts))
    out.write_text(json.dumps(dict(k=k,root=roots,nodes=combined,shifts={str(x):orig[x] for x in sorted(shifts)}),separators=(',',':'))+'\n')
    print('unique rows',list(map(len,combined)), 'range',max(shifts), 'packed bytes',out.stat().st_size)
if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('k',type=int);p.add_argument('even',type=Path);p.add_argument('odd',type=Path);p.add_argument('out',type=Path)
    a=p.parse_args();combine(a.k,[a.even,a.odd],a.out)
