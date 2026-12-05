"""Check the combined certificate's root, its first three physical transitions and its entire executable."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.request import Request, urlopen
from zipfile import ZipFile

ARCHIVE_ID = 15911138037
ARCHIVE_SHA = "b219eef8e541e3ce68731283cb2e275f835088845d028c551c6b3fec7c45d9f0"
ORIGINAL_RUN = 47470385112
ROOT_OBJECT = "9d0a41ee4eb504848ff63cf50b0b8aa0a28774895e6d82eff22ce8b1cc3c6be3"
COMMON_OBJECT = "469d40db1ed31d59649f618d7fe88f20d43f19f80476901027274d9e06cff5df"


def fetch(endpoint):
    req = Request("https://api.github.com/repos/tharunekam/math-work/actions/artifacts/" + str(ARCHIVE_ID) + endpoint,
                  headers={"User-Agent": "W40-combined-certificate", "Accept": "application/vnd.github+json"})
    req.add_unredirected_header("Authorization", "Bearer " + os.environ["GH_TOKEN"])
    with urlopen(req, timeout=100) as stream:
        return stream.read()


def digest(raw):
    return sha256(raw).hexdigest()


def main():
    physical = Path(sys.argv[1]).resolve().read_bytes()
    stage = Path(sys.argv[2]).resolve()
    stage.mkdir(parents=True, exist_ok=True)
    lean = str(Path(sys.argv[3]).resolve())
    env = dict(os.environ, LEAN_PATH=str(stage))
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError("Incorrect compiler")
    artifact = json.loads(fetch(""))
    if artifact["workflow_run"]["id"] != ORIGINAL_RUN or artifact["digest"] != "sha256:"+ARCHIVE_SHA:
        raise ValueError("Incorrect original 60-piece/59-join artifact")
    archive = fetch("/zip")
    if digest(archive) != ARCHIVE_SHA or len(archive) != artifact["size_in_bytes"]:
        raise ValueError("Unverified mathematics archive")
    with ZipFile(BytesIO(archive)) as bundle:
        names = set()
        for entry in bundle.infolist():
            name = Path(entry.filename).name
            if name.endswith(".olean") or name == "DisjointInitial.lean":
                if not re.fullmatch(r"[a-zA-Z0-9_]+\.(?:lean|olean)", name) or name in names:
                    raise ValueError("Ambiguous dependency "+name)
                names.add(name)
                (stage/name).write_bytes(bundle.read(entry))
    for filename, pin in [("Joined0x1899.olean", ROOT_OBJECT), ("Common.olean", COMMON_OBJECT)]:
        if digest((stage/filename).read_bytes()) != pin:
            raise ValueError("Incorrect upstream kernel object "+filename)
    src = physical.decode("utf-8")
    root_begin = src.index("namespace W40DisjointInitial\n")
    marker = "end W40DisjointInitial\n"
    root_end = src.index(marker, root_begin) + len(marker)
    root = "import Joined0x1899\n" + src[root_begin:root_end] + "#print axioms W40DisjointInitial.good\n"
    if "@all_good 1899 17329 Joined0x1899.chunk" not in root:
        raise ValueError("Original dimensions are missing")
    # Compile the exact extracted root at the public default settings; the source carries its own local bounds.
    (stage/"DisjointInitial.lean").write_text(root)
    records = {}
    def check(label, args, expected):
        cmd = [lean] + args
        start = time.monotonic()
        proc = subprocess.run(cmd, cwd=stage, env=env, text=True, capture_output=True)
        rec = {"command": args, "exit": proc.returncode, "stdout": proc.stdout, "stderr": proc.stderr,
               "seconds": round(time.monotonic()-start,3)}
        records[label] = rec
        print("W40_COMBINED_CHECK="+json.dumps({label: rec}), flush=True)
        if proc.returncode or proc.stderr or "warning:" in proc.stdout or "sorryAx" in proc.stdout or expected not in proc.stdout:
            raise ValueError("Failed "+label)
    check("scoped_seed", ["-j1","-o","DisjointInitial.olean","DisjointInitial.lean"], "W40DisjointInitial.good")
    opts = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n"
    end_stage3 = src.index(opts + "def b4 :=", root_end)
    core = "import DisjointInitial\n" + src[root_end:end_stage3] + "end W40WaveTape\n"
    (stage/"Combined.lean").write_text(core + "#print axioms W40WaveTape.b3\n#print axioms W40WaveTape.result\n")
    check("three_actual_steps", ["-j1","-s","131072","-o","Combined.olean","Combined.lean"],"W40WaveTape.b3")
    if "W40WaveTape.result" not in records["three_actual_steps"]["stdout"]:
        raise ValueError("Missing original geometric transfer")
    native = """import Combined
open W40Joint W40SharedWorlds W40PackedBoard W40SharedGeometry
def main : IO Unit := do
  let original := populate members 0 ⟨17329,.empty⟩
  let seed := W40DisjointInitial.normalized
  unless (List.range 2080).all (fun k => W40MaskTrie.get seed.bits k == W40MaskTrie.get original.bits k) do
    throw (IO.userError "incorrect signed initial world set")
  let tape := (List.range 220).map (fun i => W40RiceTape.span i 1)
  unless (tape.map List.length).sum == 52664 do throw (IO.userError "incorrect number of row visits")
  let final := tape.foldl (fun old ranks => sweep (ranks.map read) W40WaveTape.mask old) seed
  unless (conflicts final 1040 &&& W40WaveTape.mask) == W40WaveTape.mask do
    throw (IO.userError "unresolved terminal worlds")
  IO.println "2080 initial columns, 52664 row visits, 17329 terminal conflicts"
"""
    expected_visits=int(sys.argv[4]) if len(sys.argv)>4 else 52664
    engine=sys.argv[5] if len(sys.argv)>5 else "original"
    if expected_visits<1 or expected_visits>52664 or engine not in {"original","specialized"}:
        raise ValueError("Unexpected proof replay configuration")
    import re
    physical_stages=len(re.findall(r"^def b\d+ := advance ",src,re.M))
    if physical_stages!=147: raise ValueError("Incorrect number of physical transitions")
    native=native.replace("List.range 220", "List.range "+str(physical_stages)).replace("52664",str(expected_visits))
    if engine=="specialized":
        anchor="=> sweep (ranks.map read)"
        if native.count(anchor)!=1 or "W40TrieFastSweep.sweepFast ((W40RiceTape.span" not in src:
            raise ValueError("Specialized propagation absent from the physical candidate")
        native=native.replace(anchor,"=> W40TrieFastSweep.sweepFast (ranks.map read)")
    (stage/"CombinedReplay.lean").write_text(native)
    check("executable_replay", ["--run","CombinedReplay.lean"],f"2080 initial columns, {expected_visits} row visits, 17329 terminal conflicts")
    manifest = {"source_sha256":digest(physical), "source_bytes":len(physical), "original_artifact":ARCHIVE_ID,
                "original_run":ORIGINAL_RUN,"run":os.environ["GITHUB_RUN_ID"], "head":os.environ["GITHUB_SHA"],
                "records":records, "row_visits":expected_visits, "engine":engine, "official_single_file_verdict":False}
    (stage/"combined-verification.json").write_text(json.dumps(manifest,indent=2)+"\n")
    print("W40_COMBINED_VERIFICATION="+json.dumps(manifest,separators=(",",":")),flush=True)


if __name__ == "__main__":
    main()
