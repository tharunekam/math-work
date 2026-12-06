"""Stage exact Git blobs for the native Windows sponsor replay."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

worker = Path(sys.argv[1])
sponsor = Path(sys.argv[2])
receipt = Path(sys.argv[3])
expected = os.environ["GITHUB_SHA"]
profile = worker / "research/sponsor-ether-population"
sha = lambda b: hashlib.sha256(b).hexdigest()
run = lambda cmd, directory: subprocess.check_output(cmd, cwd=directory, text=True).strip()
assert run(["git","rev-parse","HEAD"], ".") == expected
assert run(["git","rev-parse","HEAD"], sponsor) == "86e18fa1a764f0b208cb6de174422dfcc345dfdd"
manifest = json.loads((profile / "candidate/manifest.json").read_text(encoding="utf-8"))
folders = [profile / "candidate",worker / "research/sponsor-two-sided",worker / "research/sponsor-ge2",
           worker / "research/sponsor-sparse-ge2",worker / "candidate/seven-history"]
receipt.mkdir(exist_ok=True)
for name in manifest["checker_order"]:
    assert re.fullmatch(r"W51[A-Za-z0-9]+",name)
    paths = [directory/(name+".lean") for directory in folders if (directory/(name+".lean")).is_file()]
    assert paths, name
    source = paths[0]
    content = source.read_bytes()
    blob = hashlib.sha1(b"blob "+str(len(content)).encode()+b"\0"+content).hexdigest()
    assert blob == run(["git","rev-parse",expected+":"+source.as_posix()],"."), name
    if source.parent == profile/"candidate":
        assert sha(content)==manifest["candidate_sources"][source.name], name
    (receipt/source.name).write_bytes(content)
for script, original, output in [("ether_three_cells.py","gates-1280.json","finite-gates.json"),
                                 ("verify_ether_cones.py","verification/ether-cones-198918.json","physical-cones.json")]:
    cmd = [sys.executable,"-I",str(profile/script),str(sponsor/"lean/Ruliology/CellularAutomata/Rule30Ether.lean")]
    done = subprocess.run(cmd,check=True,capture_output=True)
    assert not done.stderr and json.loads(done.stdout) == json.loads((profile/original).read_bytes())
    (receipt/output).write_bytes(done.stdout)
    print(script,sha(done.stdout),flush=True)
