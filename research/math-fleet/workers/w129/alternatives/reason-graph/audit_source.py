"""Read the Lean numeral arrays back into geometric clauses and the reason graph."""
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,json,re,sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'cert'))
sys.path.insert(0,str(ROOT/'alternatives/reason-graph'))
from geometric_cnf import instance,FIXED
from decode import audit


def words(source, prefix):
    arrays = [(int(i),[int(x,0) for x in data.split(',')])
              for i,data in re.findall(r'^def '+prefix+r'(\d+) : Array Nat := #\[(.*)\]$', source,re.M)]
    assert [k for k,_ in arrays]==list(range(len(arrays)))
    assert all(len(w)==48 for _,w in arrays[:-1]) and len(arrays[-1][1])<=48
    return [v for _,part in arrays for v in part]


def main(source,cnf,checker,receipt):
    text=source.read_text();assets=words(text,'inputWord')
    codes=[(assets[i//64]>>(16*(i%64)))%65536 for i in range(9540)]
    assert len(codes)==len(set(codes))
    # Independent lookup by each possible tuple's combinatorial rank. This is
    # deliberately separate from the generator's descending unranking loop.
    families=[('packet',4,8),('noTrue5',5,1),('noFalse6',6,1),('joined44',2,1),('joined35',2,1),
              ('end3True',3,1),('end4True',4,1),('end4False',4,1),('end5False',5,1)]
    levels={};start=0
    for tag,k,m in families:
        for pts in combinations(range(16),k):
            at=start+m*sum(comb(v,t) for t,v in enumerate(pts,1))
            if m==1:levels[at]=(tag,*pts)
            else:
                for i in range(8):levels[at+i]=(tag,*pts,i//2,bool(i%2))
        start+=m*comb(16,k)
    for i,u in enumerate(FIXED):levels[start+i]=('unit',*u)
    geom=instance()[1];idx={key:i for i,(key,c) in enumerate(geom)}
    keep=[idx[levels[n]] for n in codes];assert keep==sorted(set(keep))
    initial=sum(1<<i for i in keep).to_bytes((len(geom)+7)//8,'little')
    nums=words(text,'graphWord');reverse=[int(f'{b:08b}'[::-1],2) for b in range(256)]
    stream=bytes(reverse[b] for n in nums for b in n.to_bytes(128,'little'))[:195435]
    assert len(nums)==(len(stream)+127)//128
    assert sha256(initial).hexdigest()=='ba11dd18c27e02e3c0e7e25ab628159d9936cfd0db1ec0184fdb4575ce177c09'
    assert sha256(stream).hexdigest()=='f990e8eb9419ba826fe2e63da3575217c97a9b206fdd670082058972989fa388'
    # Read the W93 checker guard and canonical H4 theorem directly from the source.
    assert 'def rowOK (i : Nat) : Bool := W93Rup.run db opp i ((db i).foldl W93Rup.mark 0) (hints i)' in text
    target='OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H4'
    assert text.count('theorem OMA.solution : '+target+' := by')==1
    with TemporaryDirectory(dir=receipt.parent) as temp:
        p=Path(temp);bits=p/'reasons.bin';mask=p/'inputs.bin'
        bits.write_bytes(stream);mask.write_bytes(initial)
        audit(bits,mask,cnf,checker,p/'c.json')
        result=json.loads((p/'c.json').read_text())
    result.update(source_bytes=source.stat().st_size,source_sha256=sha256(source.read_bytes()).hexdigest(),upstream_target=target)
    receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))
if __name__=='__main__':main(*(Path(x) for x in sys.argv[1:]))
