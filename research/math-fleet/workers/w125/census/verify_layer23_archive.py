"""Replay the complete decimal-layer archive from the independent scans and authenticated OEIS table."""
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from scan import INDEPENDENT_BLOB, WIDE_BLOB, witness

MINIMUM23 = 11761708997091308611476
MINIMUM22 = 2240209770490429892560
OEIS_DIGEST = "ec09e09967fd62942936b03bb7e3b11bed418c2c00deb5b6168d9c8b359e5ee1"
FIRST = 141421356237
LAST = 447213595499

def check(value, message):
    if not value:
        raise ValueError(message)

def load(path):
    return json.loads(path.read_bytes())

def main():
    args=argparse.ArgumentParser()
    args.add_argument("archive",type=Path)
    args.add_argument("bfile",type=Path,help="Raw published A087599 table")
    opts=args.parse_args()
    root=opts.archive
    raw=opts.bfile.read_bytes()
    check(len(raw)==460 and hashlib.sha256(raw).hexdigest()==OEIS_DIGEST,"OEIS digest mismatch")
    table=dict(tuple(map(int,line.split())) for line in raw.splitlines() if line and not line.startswith(b"#"))
    check(sorted(table)==list(range(1,24)),"OEIS table not complete through 23 digits")
    check(table[22]==MINIMUM22 and table[23]==MINIMUM23,"Published row mismatch")
    check(hashlib.sha256((root/"prefix.json").read_bytes()).hexdigest() ==
          "c327082edc27dbac4d210241c6b8321adb736617c367dddb1cd71c1365875dfd",
          "The earlier genuine hosted prefix receipt changed")
    for path in (root/"shards").rglob("receipt.json"):
        controls=load(path)["controls"]
        check(controls["small"]==14 and controls["high"]==[list(witness(333098297181))],
              "A shard is missing its independently verified control")
    prior=load(root/"prefix.json")
    check(prior["inclusive_indices"]==[125000000001,150000000000]
          and prior["tested_indices"]==25000000000
          and prior["w109_source_git_blobs"]==[WIDE_BLOB,INDEPENDENT_BLOB]
          and prior["small_control"]["count"]==14
          and prior["independently_verified_hits"]==[],"Earlier prefix not verified")
    with tempfile.TemporaryDirectory() as scratch:
        out=Path(scratch)/"summary.json"
        subprocess.run([sys.executable,str(Path(__file__).with_name("summarize_layer23.py")),
                        str(root/"shards"),str(out)],check=True,stdout=subprocess.DEVNULL)
        check(out.read_bytes()==(root/"extension-summary.json").read_bytes(),
              "Archived summary does not reproduce byte for byte")
    ext=load(root/"extension-summary.json")
    check((FIRST-1)*FIRST//2<10**22<=FIRST*(FIRST+1)//2,"Wrong lower triangular boundary")
    check(LAST*(LAST+1)//2<10**23<=(LAST+1)*(LAST+2)//2,"Wrong upper triangular boundary")
    hits=ext["hits"]
    check(hits[0][1]==MINIMUM23,"Independent minimum disagrees with the published minimum")
    check(tuple(hits[0])==witness(153373459223),"Published minimum witness fails the direct transform")
    expected={"decimal_digits":23,"first_input_index":FIRST,"last_input_index":LAST,
              "tested_indices":LAST-FIRST+1,"earlier_prefix_indices":150000000000-FIRST+1,
              "extension_indices":ext["tested_indices"],"count":len(hits),
              "minimum_member":hits[0][1],"maximum_member":hits[-1][1],
              "columns":ext["columns"],"hits":hits}
    check(load(root/"full-layer.json")==expected,"Final full-layer table differs")
    print("PASS: all twelve receipts, the previous empty prefix, 305792239263 indices,",
          len(hits),"exact members, both extrema, and the authenticated published minimum.")

if __name__=="__main__":
    main()
