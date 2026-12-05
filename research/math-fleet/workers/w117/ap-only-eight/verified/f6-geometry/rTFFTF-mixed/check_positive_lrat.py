"""Check the 32 mixed RUP consequences directly against the original CNF and effective row 29."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import lzma

def raw(path):
    value=path.read_bytes()
    return lzma.decompress(value) if path.suffix==".xz" else value

def parse_formula(data, count):
    lines=data.splitlines()
    assert lines[0]==f"p cnf 278 {count}".encode() and len(lines)==count+1
    clauses=[]
    for line in lines[1:]:
        items=list(map(int,line.split()))
        assert items.pop()==0 and all(1<=abs(x)<=278 for x in items)
        assert len(set(map(abs,items)))==len(items)
        clauses.append(items)
    return clauses

def main():
    app=argparse.ArgumentParser(description=__doc__)
    app.add_argument("augmented",type=Path)
    app.add_argument("evidence",type=Path)
    args=app.parse_args()
    formula=raw(args.augmented)
    assert sha256(formula).hexdigest()=="9c4a58943feef7fd8fc5628a1a5304368183883e0a9db169911d173cdbdd0c4f"
    rows=parse_formula(formula,21646)
    certificate=(args.evidence/"units32.lrat").read_bytes()
    receipt=json.loads((args.evidence/"receipt.json").read_bytes())
    assert sha256(certificate).hexdigest()==receipt["lrat_sha256"]
    candidates=parse_formula((args.evidence/"units32.cnf").read_bytes(),32)
    assert rows[21631]==receipt["geometric_row"]==[-154,-158,-179,-192,-193,-218,-237,-250]
    lines=certificate.splitlines()
    assert len(lines)==len(candidates)==32
    total=0
    for i,(line,conclusion) in enumerate(zip(lines,candidates)):
        ids=list(map(int,line.split()))
        assert ids.pop()==0 and ids.pop(0)==21647+i
        split=ids.index(0)
        clause,hints=ids[:split],ids[split+1:]
        assert clause==conclusion and 21632 in hints
        assert all(1<=h<=21602 or h==21632 for h in hints)
        facts={-literal for literal in clause}
        for j,h in enumerate(hints):
            row=rows[h-1]
            assert not any(lit in facts for lit in row)
            left=[lit for lit in row if -lit not in facts]
            if j==len(hints)-1:
                assert not left
            else:
                assert len(left)==1
                facts.add(left[0])
        total+=len(hints)
    assert total==receipt["total_hints"]==3326
    print(json.dumps({"checked_RUP_additions":len(lines),"checked_hints":total,"added_source_id":21632}))

if __name__=="__main__":
    main()
