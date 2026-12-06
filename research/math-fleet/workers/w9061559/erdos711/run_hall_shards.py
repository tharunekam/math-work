"""Partition the exact finite Hall search, saving and validating each completed shard."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

def run(executable, n, width, count, jobs, directory):
    binary_hash = sha256(executable.read_bytes()).hexdigest()
    directory = directory / f"{n}-{width}-{count}-{binary_hash[:16]}"
    directory.mkdir(parents=True, exist_ok=True)
    def one(index):
        path = directory / f"{index:04}.json"
        if path.is_file():
            r = json.loads(path.read_text())
        else:
            r = json.loads(subprocess.check_output([str(executable),str(n),str(width),
                                                    str(index),str(count)],text=True))
            r["binary_sha256"] = binary_hash
            with tempfile.NamedTemporaryFile("w",dir=directory,delete=False) as out:
                json.dump(r,out)
                out.write("\n")
                name=out.name
            os.replace(name,path)
        assert (r["n"],r["slots"],r["shard_count"],r["shard_index"],r["binary_sha256"]) == (n,width,count,index,binary_hash)
        if not r["shard_without_obstruction"]:
            d = r["rows"]
            assert len(set(d)) == len(d) and all(1 <= i <= n for i in d)
            assert [j for j in range(1,width+1) if any((r["offset"]+j)%i == 0 for i in d)] == r["neighbor_positions"]
            assert len(r["neighbor_positions"]) < len(d)
        return r
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        parts = list(pool.map(one,range(count)))
    bad = next((p for p in parts if not p["shard_without_obstruction"]), None)
    result = {"n":n,"slots":width,"all_offsets_match":bad is None,
              "families_visited":sum(p["families_visited"] for p in parts),
              "phase_nodes":sum(p["phase_nodes"] for p in parts),"shard_count":count,
              "binary_sha256":binary_hash,"shards":parts}
    if bad is not None:
        result.update({key:bad[key] for key in ["offset","rows","neighbor_positions"]})
    return result

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable",type=Path)
    parser.add_argument("n",type=int)
    parser.add_argument("width",type=int)
    parser.add_argument("--shards",type=int,default=32)
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--checkpoints",type=Path,default=Path("hall-checkpoints"))
    args = parser.parse_args()
    if args.shards<2 or args.jobs<1: parser.error("at least two shards and one worker are required")
    print(json.dumps(run(args.executable.resolve(),args.n,args.width,args.shards,args.jobs,args.checkpoints),indent=2))
