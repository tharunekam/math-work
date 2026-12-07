"""Search fixed 176-square complements of the four eleven-anchor 126 squares."""
import argparse
import json
import os
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"n51-cpsat"))
from search import self_test,solve
from validate import verify


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--shard",type=int,choices=(0,1),required=True)
    parser.add_argument("--seconds",type=int,default=360)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    board_file=HERE/"fixed-region-complete.json"
    boards=json.loads(board_file.read_bytes())["witnesses"]
    assert len(boards)==4
    self_test(True)
    workers=min(4,len(os.sched_getaffinity(0)))
    results=[]
    for i in range(args.shard,len(boards),2):
        board=boards[i]
        first=[dict(k=k,board=0,x=x,y=y,width=w,height=h) for k,x,y,w,h in board["placements"]]
        first_labels=sorted(p["k"] for p in first)
        assert verify(first_labels,[126],first)==15876
        remaining=sorted(set(range(1,52))-set(first_labels))
        result=solve(remaining,[176],seed=314229+i,seconds=args.seconds,stripes=True,workers=workers)
        result["square_126"]=board["square_mask"]
        if result["status"] in ("FEASIBLE","OPTIMAL"):
            pair=first+[dict(p,board=1) for p in result["pieces"]]
            result["complete_cells"]=verify(list(range(1,52)),[126,176],pair)
            assert result["complete_cells"]==46852
            result["complete_placements"]=pair
        results.append(result)
        print(board["square_mask"],result["status"],flush=True)
        args.output.write_text(json.dumps(results,indent=2)+"\n")


if __name__=="__main__":
    main()
