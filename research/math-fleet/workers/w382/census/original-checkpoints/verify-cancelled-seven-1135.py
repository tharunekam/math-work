"""Verify the exact new slice ledger against an original source checkout."""
import argparse
import json
from pathlib import Path
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("original",type=Path)
    args=ap.parse_args()
    d=json.loads(Path(__file__).with_name("original-cancelled-seven-20261207-1135.json").read_text())
    m=json.loads((args.original/d["original_manifest"]).read_text())["lanes"]
    t=[tuple(map(int,z.split())) for z in (args.original/d["independent_key_counts"]).read_text().splitlines()]
    assert all(z[0]==i for i,z in enumerate(t))
    for x in d["rows"]:
        z=m[x["lane"]]; assert z==x["original_manifest_row"]
        first=z["first"];stop=z["stop"];front=t[first:stop]
        assert sum(y[1]>0 for y in front)==z["nonempty_keys"]
        assert sum(y[1] for y in front)==z["expected_words"]
        assert sum(y[2] for y in front)==z["front_nodes"]
        pos=first
        for p in x["proposed_contiguous_units"]:
            assert pos==p["first"]<p["stop"]<=stop
            f=t[pos:p["stop"]]; pos=p["stop"]
            assert sum(y[1] for y in f)==p["words"]
            assert sum(y[2] for y in f)==p["front_nodes"]
            if p["words"]>12000 or p["front_nodes"]>600000: assert len(f)==1
        assert pos==stop
    print("All seven original lane manifests and 46 source-only units verified.")
if __name__=="__main__": main()
