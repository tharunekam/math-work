"""Keep just the RUP additions needed to derive the empty clause, retaining original IDs."""
from array import array
import hashlib
import json
import lzma
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent
def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def trim(path,cnf,output):
    initial=int(cnf.open('rb').readline().split()[-1])
    starts=array('Q');ids=array('I'); sizes=array('I')
    offset=0;empty=None
    with path.open('rb') as raw:
        for line in raw:
            gap=line.index(b' ')
            if line[gap+1:gap+2]!=b'd':
                index=int(line[:gap])
                starts.append(offset);ids.append(index);sizes.append(len(line))
                if line[gap+1:gap+3]==b'0 ':
                    empty=index
            offset+=len(line)
    assert empty is not None
    needed=bytearray(max(ids)+1);needed[empty]=1
    kept=0
    with path.open('rb') as raw:
        for i in range(len(ids)-1,-1,-1):
            if not needed[ids[i]]:
                continue
            kept+=1
            raw.seek(starts[i]);row=raw.read(sizes[i])
            pivot=row.index(b' 0 ')
            for hint in row[pivot+3:].split()[:-1]:
                h=int(hint)
                if h>initial:
                    needed[h]=1
    output.parent.mkdir(exist_ok=True)
    compact=hashlib.sha256();raw_size=0
    with path.open('rb') as stream,lzma.open(output,'wb',preset=2) as out:
        for i,idx in enumerate(ids):
            if needed[idx]:
                stream.seek(starts[i])
                row=stream.read(sizes[i]);out.write(row);compact.update(row);raw_size+=len(row)
    result=dict(original_steps=len(ids),retained=kept,original_bytes=path.stat().st_size,
                retained_bytes=raw_size,xz_bytes=output.stat().st_size,cnf_sha256=digest(cnf),
                proof_sha256=compact.hexdigest())
    print(path.name,result,flush=True)
    return result

def run_all():
    cases=['corner9-proof','depth12-proof','catalog-proof','A0-proof','A2-proof','B-proof']
    records={}
    for name in cases:
        base=ROOT/('prior-clean/runs' if name in cases[:2] else 'models')
        records[name]=trim(base/(name+'.lrat'),base/(name+'.cnf'),ROOT/'proofs'/(name+'.lrat.xz'))
    (ROOT/'fixed-hashes.json').write_text(json.dumps(records,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__':
    run_all()
