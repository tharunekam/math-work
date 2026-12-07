"""Read independently checkable W17R original-LRAT cases. All numbering is 1-based DIMACS."""
import argparse, hashlib, json
from pathlib import Path
from compile_cases import physical_source, replay

def records(data):
    if data[:5]!=b'W17R\x01':
        raise ValueError('incorrect W17R version')
    pos=5
    def integer():
        nonlocal pos
        v=0
        for shift in range(0,35,7):
            if pos>=len(data):
                raise ValueError('truncated natural number')
            c=data[pos];pos+=1;v|=(c&127)<<shift
            if c<128:return v
        raise ValueError('noncanonical or oversized number')
    def signed():
        u=integer()
        return u//2 if u%2==0 else -(u//2)-1
    for _ in range(integer()):
        case,n=integer(),integer();steps=[]
        for _ in range(n):
            row=[signed() for _ in range(integer())]
            p=0;hints=[]
            for _ in range(integer()):
                p+=signed();hints.append(p)
            steps.append([row,hints])
        yield case,steps
    if pos!=len(data):
        raise ValueError('trailing unconsumed bytes')

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("roster",type=Path)
    ap.add_argument("parts",nargs='+',type=Path)
    ap.add_argument("--output",type=Path)
    args=ap.parse_args()
    roster_bytes=args.roster.read_bytes()
    assert hashlib.sha256(roster_bytes).hexdigest()=="31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612"
    roster=json.loads(roster_bytes); D,_=physical_source()
    seen=set();n=0;h=0
    if args.output:args.output.mkdir(parents=True,exist_ok=True)
    for f in args.parts:
        for id,steps in records(f.read_bytes()):
            assert id not in seen;seen.add(id);db=D.copy()
            for row,hints in steps:
                replay(db,row,hints);db.append(row);h+=len(hints)
            assert steps[-1][0]==[-x for x in roster[id]]
            n+=len(steps)
            if args.output:
                content=[dict(id=id,guard=roster[id],steps=steps)]
                (args.output/f"case{id}.json").write_text(json.dumps(content,separators=(',',':'))+"\n")
    print(json.dumps(dict(ordinarily_checked=False,positive_source_replay=True,
                          cases=len(seen),case_ids=sorted(seen),actions=n,hints=h)))
if __name__=="__main__":main()
