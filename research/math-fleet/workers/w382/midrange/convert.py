"""Rebuild the physical windows independently and translate unit trees into ordinary affine certificates."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
BANK=((4,3),(12,8),(18,11),(24,14))

def translate(half,mask,tree,rows,upper):
    def visit(t,yes,no):
        if t[0]==2:
            _,column,on,off=t
            assert 0<=column<half and not (yes|no)>>column&1
            a,n1,l1=visit(on,yes|1<<column,no)
            b,n2,l2=visit(off,yes,no|1<<column)
            return ["s",half+column,a,b],n1+n2+1,l1+l2
        denominator,*indices=t
        assert denominator in (0,1) and all(type(i) is int and 0<=i<len(rows) for i in indices)
        selected=mask|(yes<<half)
        excluded=(((1<<half)-1)^mask)|(no<<half)
        coefficients=[0]*(2*half)
        terms=[];cost=0
        for i in indices:
            a,d,w,c=rows[i]
            assert (w,c) in BANK and a+(w-1)*d<2*half
            terms.append([a,d,w,c,1]);cost+=c
            for k in range(w):coefficients[a+k*d]+=1
        slack=sum(max(0,denominator-c) for i,c in enumerate(coefficients) if not excluded>>i&1)
        credit=sum(max(0,c-denominator) for i,c in enumerate(coefficients) if selected>>i&1)
        assert cost+slack<(upper+1)*denominator+credit
        return ["l",denominator,terms],1,1
    return visit(tree,0,0)

def convert(stem,output):
    claimed=json.loads(stem.with_suffix(".json").read_bytes())
    width,upper=claimed["width"],claimed["upper"]
    half=width//2
    expected=next(x for x in json.loads((HERE/"expected.json").read_bytes())["results"] if x["width"]==width)
    for k,v in expected.items():
        assert k in claimed and claimed[k]==v,(k,claimed.get(k),v)
    rows=[(a,d,w,c) for w,c in BANK for d in range(1,(width-1)//(w-1)+1)
          for a in range(width-(w-1)*d) if a+(w-1)*d>=half]
    assert len(rows)==expected["physical_rows"]
    output.mkdir(parents=True,exist_ok=True)
    target=output/f"physical{half}.jsonl.gz"
    hash_raw=hashlib.sha256();sizes=Counter();nodes=leaves=largest=0;last=-1
    with gzip.open(stem.with_suffix(".jsonl.gz"),"rb") as raw,target.open("wb") as f,gzip.GzipFile(
            filename="",fileobj=f,mode="wb",mtime=0,compresslevel=4) as g:
        for line in raw:
            hash_raw.update(line)
            mask,tree=json.loads(line)
            assert last<mask<1<<half and mask.bit_count()>=upper//2+1
            assert all(not(mask & mask>>d & mask>>(2*d) & mask>>(3*d)) for d in range(1,(half-1)//3+1))
            last=mask;sizes[mask.bit_count()]+=1
            orig,n,l=translate(half,mask,tree,rows,upper)
            nodes+=n;leaves+=l;largest=max(largest,n)
            g.write((json.dumps([mask,orig],separators=(",",":"))+"\n").encode())
    assert hash_raw.hexdigest()==claimed["raw_sha256"]
    assert {str(k):v for k,v in sizes.items()}==expected["halves"]
    assert (nodes,leaves,largest)==tuple(expected[k] for k in ("nodes","leaves","largest"))
    result=dict(width=width,upper=upper,verified=dict(profiles=sum(sizes.values()),leaves=leaves),
                physical_sha256=hashlib.sha256(target.read_bytes()).hexdigest(),unit_trace=claimed,
                lean="pending")
    (output/f"width-{width}.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("input",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    convert(args.input,args.output)
