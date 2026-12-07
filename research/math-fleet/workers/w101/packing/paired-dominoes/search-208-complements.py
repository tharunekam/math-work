"""Search a complete 200- or 210-square with the two fixed, verified boards beside it."""
import argparse
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("raw_packing",HERE/"pack-signed-140.py")
packing=importlib.util.module_from_spec(spec)
spec.loader.exec_module(packing)

def save(directory,name,data):
    (directory/name).write_text(json.dumps(data,indent=2)+"\n")

def validate_seed(rows, labels, width, height):
    assert sorted(t[0] for t in rows)==sorted(labels)
    cells=bytearray(width*height)
    for k,x,y,w,h in rows:
        assert sorted((w,h))==[k,k+1] and min(x,y)>=0 and x+w<=width and y+h<=height
        for yy in range(y,y+h):
            start=yy*width+x
            assert not any(cells[start:start+w])
            cells[start:start+w]=bytes([1])*w
    return sum(cells)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("prefix",type=int,choices=[63,67])
    parser.add_argument("output",type=Path)
    parser.add_argument("--seconds",type=int,default=1800)
    parser.add_argument("--workers",type=int,default=4)
    args=parser.parse_args()
    assert args.seconds>0 and args.workers>0
    args.output.mkdir(parents=True,exist_ok=True)
    cases=json.loads((HERE/"two-boards-with-208.json").read_text())
    case=next(c for c in cases if c["prefix"]==args.prefix)
    seeds=json.loads((HERE/"208-complement-seeds.json").read_text())
    seed=next(c for c in seeds if c["prefix"]==args.prefix)
    pool=case["complement"]["labels"]
    side=case["complement"]["side"]
    fixed_labels=[]
    for board in case["fixed"]:
        keys=[t[0] for t in board["placements"]]
        packing.validate(board["placements"],board["side"],keys)
        fixed_labels.extend(keys)
    assert sorted(fixed_labels+pool)==list(range(1,args.prefix+1))
    assert sum(k*(k+1) for k in pool)==side**2
    full=seed["all"]
    assert validate_seed(full["tiles"],pool,*full["box"])==side**2

    control=[[9,0,0,9,10],[6,0,10,7,6],[5,7,10,5,6],[4,12,11,4,5],
             [3,12,8,4,3],[2,9,8,3,2],[7,9,0,7,8]]
    packing.validate(control,16,[2,3,4,5,6,7,9])
    check=packing.solve(control,16,30,1)
    save(args.output,"positive-control.json",check)
    assert check.get("board")
    reports=[]
    # Narrow coordinates provide a warm start. The second pass restores every legal coordinate.
    for radius,seconds in [(10,min(90,args.seconds)),(None,args.seconds)]:
        result=packing.solve(full["tiles"],side,seconds,args.workers,radius)
        reports.append(result)
        save(args.output,"cp-results.json",reports)
        if "board" in result:
            packing.validate(result["board"],side,pool)
            boards=[b["placements"] for b in case["fixed"]]+[result["board"]]
            save(args.output,"three-board-packing.json",{
                "prefix":args.prefix,"sides":[b["side"] for b in case["fixed"]]+[side],"boards":boards})
            break

if __name__=="__main__":
    main()
