"""Make concrete kernel-reducible scalar Gram tables from the integer witness."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

def pack(seq,width,offset):
    number=0
    for item in reversed(seq):
        assert type(item) is int and 0<=item+offset<2**width
        number=(number<<width)+(item+offset)
    for i,item in enumerate(seq):
        assert ((number>>(width*i))%(2**width))-offset==item
    return hex(number)

def main(source,directory):
    source=Path(source).read_bytes()
    assert hashlib.sha256(source).hexdigest()=='630f14a887d2aa5464d53614ba91c64413d64bd6f1b39f088bbdf35b9cba3a3b'
    cert=json.loads(gzip.decompress(source))
    directory=Path(directory)
    directory.mkdir(exist_ok=True,parents=True)
    index=[]
    for j,(key,(A,C,V)) in enumerate(sorted(cert['tables'].items())):
        assert (len(A),len(C),len(V))==(329,657,329)
        slack=max(0,max(2*A[a]*A[b]-C[a+b]-V[a-b] for a in range(329) for b in range(a+1)))
        fname=f'ScalarGram{j:02d}'
        center=[tag[2] for tag,weight in cert['dual'] if tag[0]=='spectrum' and tag[1]==key]
        assert len(center)==1
        header=('import SpectralTable\n\nnamespace Erdos28.SpectralTable.'+fname+'\n'
            +'set_option maxRecDepth 1000000\nset_option maxHeartbeats 24000000\n\n'
            +'def data : Data :=\n  ⟨'+pack(A,22,2**20)+',\n   '
            +pack(C,42,2**40)+',\n   '+pack(V,42,2**40)+f', {slack}⟩\n')
        blocks=list(range(0,329,32))
        text=header
        for start in blocks:
            n=min(32,329-start)
            text+=f'private theorem chunk{start} : rows data {start} {n} = true := by decide +kernel\n'
        text+='\ntheorem pairs (a b : Nat) (ha : a < 329) (hb : b ≤ a) :\n'
        text+='    2*data.feature a*data.feature b ≤ data.sumWeight (a+b) + data.diffWeight (a-b) + data.slack := by\n'
        for start in blocks[:-1]:
            n=min(32,329-start)
            text+=f'  by_cases h{start} : a < {start+n}\n  · exact from_rows data {start} {n} a b chunk{start} (by omega) (by omega) hb\n'
        start=blocks[-1];n=329-start
        text+=f'  exact from_rows data {start} {n} a b chunk{start} (by omega) (by omega) hb\n'
        text+=f'\nend Erdos28.SpectralTable.{fname}\n#print axioms Erdos28.SpectralTable.{fname}.pairs\n'
        path=directory/(fname+'.lean');path.write_text(text)
        index.append(dict(module=fname,key=key,slack=slack,center=center[0],sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
    (directory/'index.json').write_text(json.dumps(index,indent=2)+'\n')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('source')
    parser.add_argument('out')
    a=parser.parse_args()
    main(a.source,a.out)
