"""Run the bounded subgraph matcher, check its injections and save their exact images."""
import argparse
import json
from pathlib import Path
import subprocess

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ['certificate','matcher','output']:
        p.add_argument(arg,type=Path)
    a=p.parse_args()
    rows=[row['rows'] for row in json.loads(a.certificate.read_text())['nodes']]
    request=str(len(rows))+'\n'+'\n'.join(str(len(r))+' '+' '.join(map(str,r)) for r in rows)+'\n'
    result=subprocess.run([str(a.matcher.resolve())],input=request,text=True,capture_output=True,check=True)
    found={}
    for line in result.stdout.splitlines():
        i,j,*f=map(int,line.split())
        if not (len(f)==len(rows[i])==len(set(f)) and all(0<=v<len(rows[j]) for v in f)):
            raise ValueError(f'invalid vertex injection between rows {i}, {j}')
        if any((r>>z)&1 and not ((rows[j][f[u]]>>f[z])&1) for u,r in enumerate(rows[i]) for z in range(len(f))):
            raise ValueError(f'edge missing in claimed embedding between rows {i}, {j}')
        found[f'{i},{j}']=f
    if not all(f'{i},{i}' in found for i in range(len(rows))):
        raise ValueError('a representative lacks its identity embedding')
    a.output.write_text(json.dumps(found,separators=(',',':')))
    print(f'{len(found)} independently checked injections')
