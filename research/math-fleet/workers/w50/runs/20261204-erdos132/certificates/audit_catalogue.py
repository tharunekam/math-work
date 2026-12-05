"""Independently compare every emitted Lean page entry to the primary TSV record."""
import argparse
import hashlib
from pathlib import Path
import re

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('models',type=Path)
parser.add_argument('catalogue',type=Path)
a=parser.parse_args()
rows=[]
for position,line in enumerate(a.models.read_text().splitlines()):
    id_str,kind,n_str,edges=line.split()
    n=int(n_str)
    if int(id_str)!=position or kind not in {'K','F'} or not 4<=n<=9 or len(edges)!=n*(n-1)//2 or set(edges)-set('0123'):
        raise ValueError(f'invalid primary model {position}')
    rows.append((n,int(edges[::-1],4),kind=='K'))
src=a.catalogue.read_text()
for field,col,typ in [('sites',0,'Nat'),('codes',1,'Nat'),('kept',2,'Bool')]:
    names=[]; values=[]
    for number,body in re.findall(rf'(?m)^@\[expose\] def {field}Page(\d+) : Array {typ} := #\[([^\]]*)\]',src):
        if int(number)!=len(names):raise ValueError(f'non-sequential {field} data page')
        names.append(f'{field}Page{number}')
        page=[x.strip() for x in body.split(',')]
        if not 1<=len(page)<=64:raise ValueError('unbounded data literal')
        if typ=='Bool':
            if any(x not in ['true','false'] for x in page):raise ValueError('invalid Boolean entry')
            values.extend(x=='true' for x in page)
        else:values.extend(map(int,page))
    directory=re.search(rf'(?m)^@\[expose\] def {field}Array : Array \(Array {typ}\) := #\[([^\]]*)\]',src)
    if directory is None or [x.strip() for x in directory[1].split(',')]!=names:raise ValueError(f'invalid {field} page directory')
    if values!=[row[col] for row in rows] or len(names)!=(len(rows)+63)//64:raise ValueError(f'{field} does not match the source catalogue')
    print(f'{field}: {len(values)} entries, {len(names)} bounded pages, all match')
print(f'models sha256 {hashlib.sha256(a.models.read_bytes()).hexdigest()}')
print(f'catalogue sha256 {hashlib.sha256(a.catalogue.read_bytes()).hexdigest()}')
