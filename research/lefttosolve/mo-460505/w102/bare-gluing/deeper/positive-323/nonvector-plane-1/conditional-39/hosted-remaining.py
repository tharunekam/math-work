"""Independently certify one of ten remaining translated-line choices for P1 plus 39."""
import argparse
import base64
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import zlib

ROOT = Path("research/lefttosolve/mo-460505/w102")
SOURCE = ROOT / "bare-gluing/deeper/positive-323"
SHORT = SOURCE / "short-domain"
PLANE = SOURCE / "nonvector-plane-1"
CASES = PLANE / "conditional-39"
MASKS = [SHORT / f"{n}-forbidden-sums.json" for n in ("nonvector","bose","pencil","symmetric","implication","conditional")]

def read(path):
    return json.loads(path.read_bytes())

def write(path, value):
    path.write_text(json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n")

def run(*args):
    subprocess.run([str(a) for a in args], check=True)

def prepare(work):
    work.mkdir(parents=True, exist_ok=True)
    archive = read(SHORT / "nonvector-fragments.json")
    decoded = zlib.decompress(base64.b64decode(archive["data"], validate=True))
    assert sha256(decoded).hexdigest() == archive["decoded_sha256"]
    (work / "fragments.json").write_bytes(decoded)
    exterior = read(SHORT / "p1-verified-outside-520.json")
    extra = sorted(exterior["added_points_relative_to_513"])
    assert extra == [224,707,806,1015,1022,1508,1579]
    write(work / "extra.json", extra)
    run("python", CASES/"prepare-signed-39.py", CASES, SHORT, MASKS[-1], work)
    run("g++","-O3","-std=c++17",CASES/"witness-39-bitset.cpp","-o",work/"solver")

def classify(t, work, out):
    partial = read(CASES / "partial-signed-39.json")
    assert t in partial["open_signed_roots"] and partial["root_pairs"] == [[1132,530],[1376,42],[1860,1258]]
    assert partial["direction"] == 1334
    group = work / str(t)
    group.mkdir(parents=True, exist_ok=True)
    write(group/"root.json",{"dir":1334,"opts":[t]})
    run("node",CASES/"physical-signed-39.mjs",SHORT/"stabilized-hulls.mjs",SHORT/"direct-census.json",
        SHORT/"translated-census.json",work/"fragments.json",CASES/"signed-input-39.json",
        group,group/"root.json",work/"extra.json",*MASKS)
    physical = group / f"signed-{t}.json"
    mask_args = [v for path in MASKS for v in ("--mask",path)]
    run("python",CASES/"verify-signed-hulls.py","--geometry",ROOT/"bare-gluing/deeper","--canonical",ROOT/"constructions",
        "--fragments",work/"fragments.json","--initial",CASES/"signed-input-39.json","--physical",physical,
        "--output",group/"replay.json",*mask_args)
    replay = read(group/"replay.json")
    status = "EXCLUDED"
    result = None
    if replay["base_obstruction"] is None:
        run("python",CASES/"make-conditional-data.py",work/"data.txt",physical,group/"conditional.txt")
        run(work/"solver",group/"conditional.txt",work/"forbid.bin",3_000_000,1,1,group/"result.tsv",t,t+1)
        row = (group/"result.tsv").read_text().split()
        assert int(row[0]) == t and row[1] in {"STATIC","EXCLUDED","UNRESOLVED","POSITIVE"}
        status = {"STATIC":"EXCLUDED","EXCLUDED":"EXCLUDED","UNRESOLVED":"NODE_LIMIT","POSITIVE":"CANDIDATE"}[row[1]]
        if status=="CANDIDATE":
            assert row[42]=="S" and len(set(map(int,row[15:42])))==27
        result = row
    raw = physical.read_bytes()
    record={"sample":323,"plane":1,"required_point":39,"signed_difference":1334,"signed_sum":t,
            "node_limit":3_000_000,"status":status,"physical_replay":replay,"signed_search_transcript":result,
            "binary_sha256":sha256((work/"solver").read_bytes()).hexdigest(),
            "scientific_base":subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip(),
            "physical_sha256":sha256(raw).hexdigest(),"physical_zlib_base64":base64.b64encode(zlib.compress(raw,9)).decode(),
            "ambient_completion_proved":False}
    write(out,record)
    print(t,status,replay["optional_tested"],replay["remaining_optional"],flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work",type=Path)
    parser.add_argument("--sum",type=int)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    if args.sum is None:
        assert args.output is None
        prepare(args.work.resolve())
    else:
        assert args.output is not None
        classify(args.sum,args.work.resolve(),args.output)
