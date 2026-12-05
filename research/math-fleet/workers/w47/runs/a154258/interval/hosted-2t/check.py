"""Check and retain each parity receipt for a disjoint contiguous range."""
import argparse
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("request", type=Path)
    parser.add_argument("shard", type=int)
    args = parser.parse_args()
    cfg = json.loads(args.request.read_text())
    low, high, shards, width = (cfg[x] for x in ("lower", "upper", "shards", "step"))
    assert 5 <= low <= high <= 2_000_000_000_000 and 1 <= args.shard <= shards
    n = high-low+1
    a = low+n*(args.shard-1)//shards
    b = low+n*args.shard//shards-1
    assert a <= b and width > 0
    total=0
    for x in range(a,b+1,width):
        y=min(b,x+width-1)
        for parity in ("even","odd"):
            cmd = [str(args.binary.resolve()), str(x), str(y), parity]
            result=subprocess.run(cmd,capture_output=True,text=True)
            print(result.stdout,end="",flush=True)
            if result.stderr:
                print(result.stderr,end="",flush=True)
            result.check_returncode()
            line,=result.stdout.splitlines()
            row=dict(field.split("=") for field in line.split())
            count=(y+int(parity=="odd"))//2-(x-1+int(parity=="odd"))//2
            assert int(row["low"])==x and int(row["high"])==y and row["parity"]==parity
            assert int(row[parity+"_count"])==count and int(row["uncovered"])==0
            assert int(row["small_shift_hits"])+int(row["large_shift_hits"])==count
            total+=count
    assert total==b-a+1
    print(json.dumps({"shard":args.shard,"lo":a,"hi":b,"total_inputs":total,"uncovered":0}))


if __name__=="__main__":
    main()
